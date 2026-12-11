FROM python:3.13-slim

WORKDIR /app
COPY app.py csv_data_manager.py local_sync_agent.py migrate_pg_to_csv.py index.html equipment_specs.json ./
COPY Equipments ./Equipments

ENV LAB_DASH_CLOUD=1
ENV PORT=8765
EXPOSE 8765

CMD ["sh", "-c", "python app.py --cloud --host 0.0.0.0 --port ${PORT:-8765} --equipment-dir /app/Equipments --data-dir /app/data"]
