[ -d "$RUNNER_TEMP/check-logs" ] || exit 0
docker ps -q | xargs -r docker kill > /dev/null 2>&1 || true
chmod -R u+rwX -- "$RUNNER_TEMP/check-logs" || true
find "$RUNNER_TEMP/check-logs" -type l -delete
