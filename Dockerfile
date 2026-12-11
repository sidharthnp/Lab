FROM python:3.13-slim

WORKDIR /app
COPY requirements.txt ./
RUN pip install --no-cache-dir -r requirements.txt
COPY app.py index.html ./
COPY Equipments ./Equipments

ENV LAB_DASH_CLOUD=1
ENV PORT=8765
EXPOSE 8765

CMD ["sh", "-c", "python app.py --cloud --host 0.0.0.0 --port ${PORT:-8765} --equipment-dir /app/Equipments --data-dir /app/data"]
