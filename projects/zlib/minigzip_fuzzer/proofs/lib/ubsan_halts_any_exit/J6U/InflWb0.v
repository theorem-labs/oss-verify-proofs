(*        (Part D, unit E cell E9z-m, 2026-10-28): the model facts the J6U call layer takes as named hypotheses for the
   windowBits 0 states (       , E9z-model). With a zlib / gzip wrapper (wrap <> 0) wbits is 0 only before a header
   (HEAD, or BAD after a bad first byte), and then there is no window: patch 15 frees it in inflateReset2(.., 0).
   A call that produced output passed a header, which set wbits from CINFO (8..23). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate InflateInv
     InflateInvKit InflateInvLoop InflateInvApi InflateInvCall InflateInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvW.   (* E9z window (      ): WCL *)
Import ListNotations.
Local Open Scope Z_scope.

(** The window bits SRNGq allows, in the ruled E9z form (             21:2xZ). Today's SRNGq (8..15) implies it; when
    E9z-model relaxes SRNGq, only this proof changes. *)
Lemma sr_wb : forall s, SRNGq s -> 0 <= is_wbits s <= 23.   (* E9z window (      ): r8's range; the mode facts are LX's *)
Proof. intros s H. do 8 (destruct H as [_ H]). destruct H as [H _]. lia. Qed.

(** WIN0: no window while wbits is 0 (wrap <> 0). FALSE as stated (      's census 10-31 02:52Z: UIc allows a window at
    wbits 0, WCL forbids it); no call theorem takes it any more, they take the entry state's WCL and use
    spec/zmodel/InfcWb0.win0 *)
Definition win0_stmt : Prop := forall s, UIc s -> is_wrap s <> 0 -> is_wbits s = 0 -> is_window_blk s = None.

(** ASKWB: a call entered with wbits 0 or 8..23 that produced output leaves with wbits >= 8 *)
Definition askwb_stmt : Prop := forall (iv : ivariant) (flush : Z) s zc s' c' r',   (* E9z window:        's InfcWb0.askwb *)
  UIc s -> WCL s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> is_wrap s <> 0 -> is_mode s' < BAD ->
  inf_loop iv flush (W1M s (icall_of_zcall zc)) = (SLeave, mkW s' c' r') ->
  ir_out r' <> ir_left r' -> 8 <= is_wbits s'.
