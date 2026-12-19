(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of DenLinkP.v (md5 90174c2d), made by
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, denied window; gzio): the line's denied post is IRealS.inflate_den's result.
   J6P/ICallN6.inflate_fl_denied leaves the state at `iset_mode (sL (sR sx rx) (cR cx rx) rx) MEM` and the z_stream at
   `zret_of_icall (cL v ..) Z_MEM_ERROR` over TWF's loop record; IRealS.inflate_den (pc-inflate 21:44Z ruling (a),
   b8ad2b50) returns lv_preI's state and call at MEM over the same loop.       's DU/Zi/ZiInflDU.lv_pre_leave at J6P.
   NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateHmBridge InflateInvApi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require InflCtx6 Infl6B Infl6C.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS IRealSBr.
Local Open Scope Z_scope.

Lemma zret_mem_eq : forall c1 c2 r1 r2 r, zret_of_icall c1 r1 = zret_of_icall c2 r2 -> zret_of_icall c1 r = zret_of_icall c2 r.
Proof.
  intros c1 c2 r1 r2 r H.
  pose proof (f_equal zr_consumed H) as H1. pose proof (f_equal zr_output H) as H2. pose proof (f_equal zr_strm H) as H3.
  unfold zret_of_icall in *. cbn [zr_consumed zr_output zr_strm] in H1, H2, H3. rewrite H1, H2, H3. reflexivity.
Qed.

Section Den.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** J6P's leave (Infl6C.sL / cL over Infl6B's RESTORE) is the bridge's lv_pre, at the MEM return *)
Lemma lv_pre_leave6p : forall (v : InflCtx6.icv) sx cx rx,
  ir_in rx = InflCtx6.cv_NI v - 4 -> 0 <= ir_out rx - ir_left rx < 2 ^ 32 ->
  fst (InflateHmBridge.lv_pre (mkW sx cx rx)) = Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx
  /\ zret_of_icall (snd (InflateHmBridge.lv_pre (mkW sx cx rx))) Z_MEM_ERROR
     = zret_of_icall (Infl6C.cL v (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR.
Proof.
  intros v sx cx rx HI HO.
  pose proof (InflateHmBridge.leave_tail_U 0 (mkW sx cx rx) (fun s => s)
                (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)) as E1.
  rewrite Infl6B.RESTORE_eq in E1. cbn [w_s w_c w_r] in E1.
  rewrite (Infl6C.leave_tail_eq v 0 (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx eq_refl eq_refl eq_refl HI HO) in E1.
  pose proof (f_equal fst E1) as EA. pose proof (f_equal snd E1) as EB. cbn [fst snd] in EA, EB.
  split; [symmetry; exact EA|].
  symmetry. exact (zret_mem_eq _ _ _ _ Z_MEM_ERROR EB).
Qed.

(** the twin's denied call, as the walk leaves it *)
Theorem den_twin : forall (v : InflCtx6.icv) s zc flush sx cx rx,
  inflateStateCheck s = false ->
  inf_loop ivar_ref flush (InflateInvApi.W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx) ->
  ir_in rx = InflCtx6.cv_NI v - 4 -> 0 <= ir_out rx - ir_left rx < 2 ^ 32 ->
  IRealS.inflate_den ivar_ref s zc flush
  = (iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM,
     zret_of_icall (Infl6C.cL v (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR).
Proof.
  intros v s zc flush sx cx rx Hc EQL HI HO.
  rewrite (IRealSBr.inflate_den_went ivar_ref s zc flush Hc), InflateHmBridge.went_W1M, EQL. cbv beta iota.
  unfold InflateHmBridge.lv_fin. destruct (lv_pre_leave6p v sx cx rx HI HO) as (E1 & E2). rewrite E1, E2. reflexivity.
Qed.

End Den.
