(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List String Ascii.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope Z_scope.

Definition errmsg_strings : list string := [
  "No error information"%string;    
  "Operation not permitted"%string;    
  "No such file or directory"%string;    
  "No such process"%string;    
  "Interrupted system call"%string;    
  "I/O error"%string;    
  "No such device or address"%string;    
  "Argument list too long"%string;    
  "Exec format error"%string;    
  "Bad file descriptor"%string;    
  "No child process"%string;    
  "Resource temporarily unavailable"%string;    
  "Out of memory"%string;    
  "Permission denied"%string;    
  "Bad address"%string;    
  "Block device required"%string;    
  "Resource busy"%string;    
  "File exists"%string;    
  "Cross-device link"%string;    
  "No such device"%string;    
  "Not a directory"%string;    
  "Is a directory"%string;    
  "Invalid argument"%string;    
  "Too many open files in system"%string;    
  "No file descriptors available"%string;    
  "Not a tty"%string;    
  "Text file busy"%string;    
  "File too large"%string;    
  "No space left on device"%string;    
  "Invalid seek"%string;    
  "Read-only file system"%string;    
  "Too many links"%string;    
  "Broken pipe"%string;    
  "Domain error"%string;    
  "Result not representable"%string;    
  "Resource deadlock would occur"%string;    
  "Filename too long"%string;    
  "No locks available"%string;    
  "Function not implemented"%string;    
  "Directory not empty"%string;    
  "Symbolic link loop"%string;    
  "No error information"%string;    
  "No message of desired type"%string;    
  "Identifier removed"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "Device not a stream"%string;    
  "No data available"%string;    
  "Device timeout"%string;    
  "Out of streams resources"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "Link has been severed"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "Protocol error"%string;    
  "Multihop attempted"%string;    
  "No error information"%string;    
  "Bad message"%string;    
  "Value too large for data type"%string;    
  "No error information"%string;    
  "File descriptor in bad state"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "Illegal byte sequence"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "No error information"%string;    
  "Not a socket"%string;    
  "Destination address required"%string;    
  "Message too large"%string;    
  "Protocol wrong type for socket"%string;    
  "Protocol not available"%string;    
  "Protocol not supported"%string;    
  "Socket type not supported"%string;    
  "Not supported"%string;    
  "Protocol family not supported"%string;    
  "Address family not supported by protocol"%string;    
  "Address in use"%string;    
  "Address not available"%string;    
  "Network is down"%string;    
  "Network unreachable"%string;    
  "Connection reset by network"%string;    
  "Connection aborted"%string;    
  "Connection reset by peer"%string;    
  "No buffer space available"%string;    
  "Socket is connected"%string;    
  "Socket not connected"%string;    
  "Cannot send after socket shutdown"%string;    
  "No error information"%string;    
  "Operation timed out"%string;    
  "Connection refused"%string;    
  "Host is down"%string;    
  "Host is unreachable"%string;    
  "Operation already in progress"%string;    
  "Operation in progress"%string;    
  "Stale file handle"%string;    
  "Data consistency error"%string;    
  "No error information"%string;    
  "Resource not available"%string;    
  "No error information"%string;    
  "Remote I/O error"%string;    
  "Quota exceeded"%string;    
  "No medium found"%string;    
  "Wrong medium type"%string;    
  "Operation canceled"%string;    
  "Required key not available"%string;    
  "Key has expired"%string;    
  "Key has been revoked"%string;    
  "Key was rejected by service"%string;    
  "Previous owner died"%string;    
  "State not recoverable"%string    
].

Definition ERRMSG_N : Z := 132.
 
Definition strerror_idx (e : Z) : Z := if (0 <=? e) && (e <? ERRMSG_N) then e else 0.
Definition bytes_of_string (s : string) : list Z := map (fun c => Z.of_nat (nat_of_ascii c)) (list_ascii_of_string s).
Definition strerror_m (e : Z) : list Z := bytes_of_string (nth (Z.to_nat (strerror_idx e)) errmsg_strings EmptyString).

Lemma errmsg_strings_length : List.length errmsg_strings = 132%nat.
Proof. reflexivity. Qed.
