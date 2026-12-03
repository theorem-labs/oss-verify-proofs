(* [comment removed for export]








 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import DslZlib.
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep ZDefStatus.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq.   (* zlib 1.4: CARq (Require only, no Import) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** the sizes deflateInit2_ gives every stream (memLevel 1-9, windowBits 9-15: wbits 8 is 9 for zlib wrappers,
    refused otherwise), kept by every later call; deflateCopy's five requests are library-sized under them *)
Definition dsz (ds : deflate_state) : Prop :=
  512 <= ds_w_size ds <= 32768 /\ 256 <= ds_hash_size ds <= 65536 /\ 128 <= ds_lit_bufsize ds <= 32768.

Definition OI_D (o : zobj) : Prop :=
  match o with
  | ZO_def _ ds => dleg ds /\ dsz ds
  | ZO_inf _ st => gmode st /\ (is_wbits st = 0 \/ 8 <= is_wbits st <= 23)   (* 0 = "from the header"; up to 23 = 8 + BITS 4: the issued inflate.c (no patch 07) adopts a header's window size before checking it, and keeps it after the check fails (pc-inflate           ) *)
                   (* zlib 1.4 (      ,           ): inflateReset restores wbits from reqbits and wrap from reqwrap, the
                      request inflateInit2 / inflateReset2 recorded; the pair's facts are the lead's
                      InflateCarReq.CARq (board        /         reqbits is 0 or 8..23 and at most 15, reqbits = 0
                      needs reqwrap <> 0, reqwrap's low two bits are 0 only for reqwrap = 0), carried here between calls
                      and handed to the hooked reset / sync statements *)
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq st
  | _ => True
  end.

(** the pair CARq reads, and the calls that leave it alone keep CARq *)
Definition rqk (s : inflate_state) : Z * Z := (is_reqwrap s, is_reqbits s).
Lemma CARq_rqk : forall s s', rqk s' = rqk s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq s'.
Proof.
  intros s s' E H. unfold rqk in E. injection E as E1 E2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq in *. rewrite E1, E2. exact H.
Qed.
Lemma rqk_bits : forall s s', rqk s' = rqk s -> is_reqbits s' = is_reqbits s.
Proof. intros s s' E. unfold rqk in E. injection E as _ E2. exact E2. Qed.

Theorem OI_D_def : forall z ds, OI_D (ZO_def z ds) -> deflateStateCheck ds = false.
Proof. intros z ds [H _]. exact H. Qed.
Theorem OI_D_inf : forall z st, OI_D (ZO_inf z st) -> inflateStateCheck st = false.
Proof. intros z st [G _]. apply (proj1 (gmode_check st)). exact G. Qed.
