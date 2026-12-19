(*         TRIAL 2026-10-30 (ZI_INFLATE_P converter route): J6S/InflA_Length carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflA_Check2p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflA_Check3p.   (* P2-A (J6U's E10): length_raw *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflGzLenp.   (* P2-A (J6U's E12): gzip LENGTH (       ) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmN6p.   (* P4c: the N-forms *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma arm_LENGTH_run : forall s c r,
  (is_wrap s = 5 \/ is_wrap s = 1) -> is_flags s = 0 ->
  arm_LENGTH (mkW s c r) = ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END)).
Proof.
  intros s c r Hw Hf. unfold arm_LENGTH. mstep1 (@gs_eq inflate_state). rewrite (wrap15_eqb0 _ Hw), Hf. change (negb false && negb (0 =? 0)) with false.
  mstep1 (@aret_eq bool). mstep1 set_mode_eq. unfold arm_DONE. mstep1 ur_eq. rewrite aleave_eq. reflexivity.
Qed.

Theorem arm_LENGTH_sim : arm_stmtN LENGTH.   (* P4c: the N-form (the gzip trailer reads the input) *)
Proof.
  intros v w R M (HN4 & _) C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
  rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) LENGTH) with arm_LENGTH.
  destruct HE as (HM & HRC & HX & (HF & HV & G8)).
  arm_begin C HM HRC HX HF HV HP.
  destruct Xwrap as [[Xw15 | (Xw0 & Xwb8)] | Xwg].
  3:{ (* P2-A (J6U's E12): gzip / auto-detect: flags = 0 is the zlib walk (InflGzLenp.length_f0), else the trailer *)
      change (arm6p_pc LENGTH) with (addr! (AddrP.f_inflate + 0x42c)).
      assert (Hw8 : 0 < is_wrap s < 8) by (clear - Xwg; destruct Xwg as [E|[E|[E|E]]]; rewrite E; lia).
      assert (Hflr : - 2 ^ 31 <= is_flags s < 2 ^ 31)
        by (destruct Xflags as [F0 | [(F1 & _ & _) | [(F1 & _) | (_ & Fg)]]]; [rewrite F0; clear; lia | rewrite F1; clear; lia | rewrite F1; clear; lia | exact Fg]).
      destruct (Z.eq_dec (is_flags s) 0) as [Hf|Hfn].
      - rewrite (InflGzLenp.arm_LENGTH_run0 s c r ltac:(clear - Hw8; lia) Hf).
        destruct (InflGzLenp.length_f0 v C s c r R M Hmode Hw8 Hf HM HRC HX HF HV RI CI) as (R' & M' & H1 & H2).
        exists R', M', pc6p_leave. split; [exact H1 | exact H2].
      - exact (InflGzLenp.length_gz v C s c r R M Hmode Xwg Hfn Hflr HM HRC HX HF HV RI CI HN4). }
  2:{ (* P2-A (J6U's E10): raw *) rewrite (InflA_Check3p.arm_LENGTH_raw s c r Xw0). change (arm6p_pc LENGTH) with (addr! (AddrP.f_inflate + 0x42c)).
      destruct (InflA_Check3p.length_raw v C s c r R M Hmode Xw0 HM HRC HX HF HV RI CI) as (R' & M' & H1 & H2).
      exists R', M', pc6p_leave. split; [exact H1 | exact H2]. }
  assert (Hf : is_flags s = 0) by (destruct Xflags as [X0 | [(_ & XM & _) | [(_ & Xr0) | (Xg & _)]]];
    [exact X0 | exfalso; rewrite Hmode in XM; destruct XM as [E|E]; cbv in E; discriminate | exfalso; destruct Xw15 as [E|E]; rewrite E in Xr0; discriminate Xr0
    | exfalso; clear - Xw15 Xg; lia]).
  rewrite (arm_LENGTH_run s c r Xw15 Hf).
  assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
  assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
  assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
  pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (wrap15_range _ Xw15) as Hwr. pose proof (wrap15_ne0 _ Xw15) as Hw0.
  pose proof (is6p_flags_h _ _ _ _ Msc) as C24. rewrite Hf in C24.
  change (arm6p_pc LENGTH) with (addr! (AddrP.f_inflate + 0x42c)).
  arm_symex ilK 16%nat [false; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 8)] v r [is_wrap s] NoVals F0
    (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x42c))) M s6p_rom) R' HR' Hfr Hms.
  all: try arm_side.
  set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16208)) in *.
  set (r' := irset_ret r Z_STREAM_END).
  assert (HM1 : LMEM v (mkW (iset_mode s DONE) c r') M1).
  { apply (LMEM_regs v (iset_mode s DONE) c r c r'); [| subst r'; reflexivity ..].
    apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
    apply (is6p_upd_mode_h M (cv_S v) _ s DONE Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
  exists R', M1, pc6p_leave. split; [subst M1; by_run Hms|].
  cbn [arm_post]. split; [reflexivity|]. split.
  2:{ subst M1 r'. cbn [ir_put irset_ret]. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
  split; [exact HM1|]. split.
  { apply (LX_step0 v s c r _ c r' HX NH NB); subst r'; try reflexivity; [live_mode_tac | cbn; unfold Z_STREAM_END; lia | exact Xmsg | bk_side]. }
  split; [apply same_blocks_mode|].
  symex_reg HR' (9%bv : reg) as G8'. symex_reg HR' (27%bv : reg) as G26'.
  unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_ret].
  regs_via Hfr; first [exact G8' | exact G26'].
Qed.
End FXG.
