(** * ZL2W.RtFsmKAX — FUZZJ (A1): __asan_stack_malloc_5's K spec at AX, JM form, at RTBA (            ,           ;
                s3; r2:           s2, the fake-only statement).  NEW.
    [rta_fsm_AXJKF]: RtM2FsJKF.rta_fsm_specJKF (the K post's fake arm alone: FF = FF0 <> 0, held at the post), and
    [rta_fsm_AXJK]: RtM2FsJK.rta_fsm_specJK from it (RtM2FsJKF.rta_fsm_specJK_of_F), at the AX instance over
    RT := RtbArA's RTBA (env := envAX with
    rt_slot5 := slot5_B, rt_flag5 := flag5_B, rt_allowB := allowBA, the instance's rt_cstatic; frame := frameAX;
    client := clientAX; ffr := ffrAX; ffresh := ffreshAX at rt_ff5 := ff5_B; ffrel := ffrelAX; ffcells := ffcellsAX;
    ffheld := ffheldAX; the link RtEnvAXLawsJK2.glk2).
    The source is W5AB/RT_B.B_fsm_run (no frame out -> the next slot ff5_B handed out, an evt).  The fresh slot of the
    pre is the runtime's next slot (RT_B.ART_fs_det_B: memory fixes frames and ff5).  The lift is ImplJAProofs'
    JM_evt, JM_ghost to the post's runtime state (GHeq: allow and ARTM read the A part, which is the same) and JM_ret;
    the result is the handed-out slot (the fake arm), with ffheldAX at the post state.
    - env at the post at B' (envAXS conjunct by conjunct, the one frame out is the config's slot);
    - frame (X = the slot's word at +24, the first rta_ff_sh shadow bytes and the slot's two cells): every kept byte outside
      X misses the munch (RT_B.W5t_target: those, the slot's last word, the 256 shadow bytes, the 208 stack bytes and
      the class-5 metadata), as in RtFsfreeKAX;
    - the link: the A part is the same, so the credit, the live list and the ceiling are.
    Named hypotheses: JM_evt's (ARTM_ms, MR_mat), the stack budget (208 <= fsstk) and a nonnegative cost. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_drv.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2FsJK RtM2FsJKF GzCallJ RtEnvAXLawsJK2 RtW5AGlueAX RtFsfreeKAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_facts.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
(* kitfix4 alias stage: Module RST := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state expanded *)
(* kitfix4 alias stage: Module RRP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep expanded *)
(* kitfix4 alias stage: Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs expanded *)
(* kitfix4 alias stage: Module RB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B expanded *)
(* kitfix4 alias stage: Module RBF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag expanded *)
(* kitfix4 alias stage: Module RBFr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame expanded *)
(* kitfix4 alias stage: Module RBD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_drv expanded *)
(* kitfix4 alias stage: Module RBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module RBS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)
(* kitfix4 alias stage: Module RCG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA expanded *)
(* kitfix4 alias stage: Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs expanded *)
(* kitfix4 alias stage: Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX expanded *)
(* kitfix4 alias stage: Module FFK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.


Lemma fs5_cells_v6 : forall (B : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.rtsB) (m : mem) (f : Z), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.ART_B B m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.frames_B B = [(f, 5%nat)] ->
  (exists jf : list byte, rw_cells psegs m f [CB (Z.to_nat rta_ff_size) jf])
  /\ (exists jsh : list byte, rw_cells psegs m (shad f) [CB (Z.to_nat rta_ff_sh) jsh]).
Proof.
  pose proof (eq_refl : rta_ff_sh = ltac:(let v := eval cbv in rta_ff_sh in exact v)) as FFSV.
  pose proof (eq_refl : rta_ff_size = ltac:(let v := eval cbv in rta_ff_size in exact v)) as FFZV.
  intros B m f HB FR.
  destruct HB as (_ & _ & _ & _ & _ & _ & _ & BR).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.frames_B in FR. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.fs5_busy_rep in BR.
  set (bl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.busy_from _ 0) in *. clearbody bl.
  destruct bl as [|p [|q r]]; cbn [map] in FR; try discriminate FR.
  pose proof (Forall_inv BR) as (W1 & W2 & _).
  assert (WF : wr_at psegs m f 2048 /\ wr_at psegs m (shad f) 256).
  { injection FR; intros; subst f. split; [exact W1| exact W2]. }
  clear W1 W2. destruct WF as (W1 & W2).
  split.
  - assert (W3 : wr_at psegs m f rta_ff_size).
    { destruct W1 as (Wa & Wn & Wi). split; [lia|]. split; [lia|]. intros i Hi. exact (Wi i ltac:(lia)). }
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_facts.wr_at_stk m _ _ W3 ltac:(lia)) as St.
    destruct (stk_bytes psegs m _ _ St ltac:(lia)) as (bs & Hl & Hbs).
    exists bs. split; [split|].
    + cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
      replace (f + rta_ff_size - f) with rta_ff_size by lia. reflexivity.
    + cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
    + cbn [cells_size csize]. exact W3.
  - assert (W3 : wr_at psegs m (shad f) rta_ff_sh).
    { destruct W2 as (Wa & Wn & Wi). split; [lia|]. split; [lia|]. intros i Hi. exact (Wi i ltac:(lia)). }
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_facts.wr_at_stk m _ _ W3 ltac:(lia)) as St.
    destruct (stk_bytes psegs m _ _ St ltac:(lia)) as (bs & Hl & Hbs).
    exists bs. split; [split|].
    + cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
      replace (shad f + rta_ff_sh - shad f) with rta_ff_sh by lia. reflexivity.
    + cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
    + cbn [cells_size csize]. exact W3.
Qed.
Section FsmKAX.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.layoutA}.
Local Notation RT := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA CE__ AR__ LAY).
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rts RT).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable fsstk : Z.
Variable cost_fm : rcX -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> Z -> Z -> Z -> mem -> Z.
Hypothesis ARTM_ms : forall Σ, mat_stable (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ARTM RT Σ).
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis FSTK : 208 <= fsstk.
Hypothesis COSTM : forall c O A n FF0 m0, 0 <= cost_fm c O A n FF0 m0.

Local Notation envX := (envAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.slot5_B rt_cstatic OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation glXP := (envAXS (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.slot5_B rt_cstatic OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation glk2X := (RtEnvAXLawsJK2.glk2 (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT)
                          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.slot5_B rt_cstatic OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation ffheldX := (ffheldAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B).
Local Notation ffrelX := (ffrelAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT)).
Local Notation ffreshX := (ffreshAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.ff5_B).

(** the fake-only form (          s2, catch 16): the K post's fake arm alone, FF = FF0 <> 0 *)
Theorem rta_fsm_AXJKF :
  @RtM2FsJKF.rta_fsm_specJKF step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState))
    (clientAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) (ffrAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) fsstk ffreshX ffcellsAX ffheldX glk2X cost_fm.
Proof.
  pose proof (eq_refl : rta_ff_sh = ltac:(let v := eval cbv in rta_ff_sh in exact v)) as FFSV.
  pose proof (eq_refl : rta_ff_size = ltac:(let v := eval cbv in rta_ff_size in exact v)) as FFZV.
  unfold RtM2FsJKF.rta_fsm_specJKF, GzCallJ.call_contractJ2.
  intros kcr rrm c0 O A n FF0 m0 COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros HE HG PRE LOS SPA FRM0.
  destruct PRE as (<- & EA0 & CLI & <- & HFR & SEPA & SEPS).
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  destruct HFR as (EFF & Σ0 & AR0 & FR0 & F50). subst FF0.
  set (FF := rcX_ff c) in *.
  subst tp.
  pose proof ART0 as (HB & HL & HD).
  pose proof AR0 as (HB0 & _ & _).
  (* no frame is out, and the next slot is the config's *)
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.ART_fs_det_B Σ Σ0 m HB HB0) as (EFR0 & EF50).
  assert (FR1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.frames_B Σ = []) by (rewrite EFR0; exact FR0).
  assert (EF5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.ff5_B Σ = FF) by (rewrite EF50; exact F50).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.geoB Σ m HB) as (GEO1 & GEO2 & GEO3 & GEO4 & GEO5 & GEO6).
  assert (FF8 : FF mod 8 = 0).
  { destruct SLOT as (q & Hq & EQ). rewrite EQ, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.fa5. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.FSB_B in *. Z.div_mod_to_equations. lia. }
  assert (SP0W : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X <= lo) by exact SP0LO.
  assert (LOB : lo <= bv_unsigned sp - 208) by (clear SEPS SEPA FFSH GEO1 FFR; lia).
  assert (SPH : bv_unsigned sp <= 2 ^ 47) by (unfold UTOP in BU; lia).
  (* the source *)
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.B_fsm_run ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m Σ lo HB MI0 FR1 ltac:(unfold STACK_WIN_X, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN in *; exact SP0W) LOB SPH STK0) as EV.
  unfold rta_fsm_pc.
  apply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_evt step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState ARTM_ms MR_mat unit (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret tt) s _ _ Σ _ EV).
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & B' & EMS & MU & WM & MI' & HB'
              & FR' & ELV & ESP & ECE & SL5 & F32 & (jf & RWF) & (jsh & RWS) & SH0s & EFST).
  rewrite EF5 in EMS, FR', F32, RWF, RWS, SH0s.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.W5t_target in MU. rewrite EF5 in MU.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.meta_place_B Σ m HB) as MP. rewrite Forall_forall in MP.
  set (W := [(FF + 24, FF + 32); (FF + 2040, FF + 2048); (shad FF, shad FF + 2048 / 8);
             (bv_unsigned sp - 208, bv_unsigned sp)] ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.meta_B Σ) in *.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.shad_add8 FF 256) as SH256. change (FF + 8 * 256) with (FF + 2048) in SH256.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_le_of (FF + 2048) lo ltac:(unfold rta_ff_cls in FFCLS; lia)) as SHLO.
  assert (FF0p : 0 <= FF) by (destruct FFR as [(F1 & _)|F1]; [unfold RTA_SEGTOP in F1; lia| change SHTOP with 17594333495296 in F1; lia]).
  assert (SH0 : shad 0 <= shad FF) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_le_of; lia).
  assert (SHB0 : shad 0 = 2147450880) by reflexivity.
  assert (SHT' : shad UTOP <= lo) by exact SHT.
  assert (SHU : shad (FF + 2048) <= shad UTOP) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_le_of; unfold rta_ff_cls in FFCLS; unfold UTOP in *; lia).
  assert (SXU : forall x, 0 <= x < UTOP -> shad 0 <= shad x < shad UTOP).
  { intros x Hx. split; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_le_of; lia|].
    unfold shad. assert (x / 8 < UTOP / 8) by (apply Z.div_lt_upper_bound; unfold UTOP in *; lia). lia. }
  assert (SP0W' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.sp0_B Σ - 0x800000 <= lo) by (change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.sp0_B Σ) in SP0W;
                                                   unfold STACK_WIN_X in SP0W; lia).
  (* the slot lies apart from the shadow and above the image *)
  assert (FFP : (RTA_SEGTOP <= FF /\ FF + 2048 <= shad 0) \/ shad UTOP <= FF) by (unfold rta_ff_cls, SHTOP in FFR; exact FFR).
  (* the image misses the write set *)
  assert (WIMG : forall a, 0x10000 <= a < RTA_SEGTOP -> outside W a).
  clear SEPS SEPA FFSH GEO1 FFR.
  { intros a Ha. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.outside_all. intros l h Hin. unfold W in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - cbn [In] in Hin. destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; change (2048 / 8) with 256;
        unfold RTA_SEGTOP in *; lia.
    - pose proof (MP _ Hin) as (M1 & M2 & M3 & M4 & M5). cbn [fst snd] in M2. unfold RTA_SEGTOP in Ha. lia. }
  (* every zone a kept byte (outside X) can be in misses the write set *)
  assert (WMISS : forall a,
     ~ (FF + 24 <= a < FF + 32) -> ~ (shad FF <= a < shad FF + rta_ff_sh) ->
     (bv_unsigned sp <= a
      \/ (exists p n, In (p, n) (rcX_live c) /\ p <= a < p + n)
      \/ (FF <= a < FF + (rta_ff_size - 8))
      \/ (exists x, (lo <= x \/ (exists p n, In (p, n) (rcX_live c) /\ p <= x < p + n) \/ (FF <= x < FF + (rta_ff_size - 8)))
                    /\ 0 <= x < UTOP /\ a = shad x)) ->
     outside W a).
  clear SEPS SEPA FFSH GEO1 FFR.
  { intros a NW NX ZONE. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.outside_all. intros l h Hin. unfold W in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - cbn [In] in Hin. destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; change (2048 / 8) with 256.
      + (* the slot's word at +24: X's *)
        destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * unfold rta_ff_cls in FFCLS. lia.
        * assert (Hl : In (p, nq) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
          destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.live_ff_apart_B Σ m p nq FF HB Hl SLOT); lia.
        * lia.
        * pose proof (SXU x Hx) as (L1 & L2). destruct FFP as [(F1 & F2)|F2]; lia.
      + (* the slot's last word *)
        destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * unfold rta_ff_cls in FFCLS. lia.
        * assert (Hl : In (p, nq) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
          destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.live_ff_apart_B Σ m p nq FF HB Hl SLOT); lia.
        * lia.
        * pose proof (SXU x Hx) as (L1 & L2). destruct FFP as [(F1 & F2)|F2]; lia.
      + (* the frame's shadow; the first rta_ff_sh bytes are X's *)
        destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * lia.
        * rewrite Forall_forall in APL. pose proof (APL _ Hp) as AP. unfold apart_shA, chunkA in AP. cbn [fst snd] in AP.
          unfold SHTOP in AP. lia.
        * destruct FFP as [(F1 & F2)|F2]; lia.
        * destruct Zx as [Zx|[(p & nq & Hp & Zx)|Zx]].
          -- pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_le_of lo x Zx) as L1. lia.
          -- assert (Hl : In (p, nq) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
             destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.live_ff_apart_B Σ m p nq FF HB Hl SLOT) as [A1|A1].
             ++ pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_lt_al x FF FF8 ltac:(lia)) as L1. lia.
             ++ pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_le_of (FF + 2048) x ltac:(lia)) as L1. lia.
          -- exfalso. apply NX. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_slot_ff x FF FF8 Zx).
      + (* the 208 bytes below sp *)
        destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * lia.
        * rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hp) as (_ & LL). cbn [fst snd] in LL. lia.
        * unfold rta_ff_size in FFLO. lia.
        * pose proof (SXU x Hx) as (L1 & L2). lia.
    - (* the class-5 metadata *)
      pose proof (MP _ Hin) as (M1 & M2 & M3 & M4 & M5). cbn [fst snd] in M1, M2, M3, M4, M5.
      clear NW NX.
      destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
      + lia.
      + assert (Hl : In (p, nq) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
        destruct (M4 p nq Hl); lia.
      + destruct (M5 FF SLOT); lia.
      + pose proof (SXU x Hx) as (L1 & L2). lia. }
  (* the runtime state at the post *)
  assert (HL' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.lay_link B') by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.lay_link in *; rewrite EFST; exact HL).
  assert (HA' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.ART_A (fst B') m') by (destruct HB' as (HA' & _); exact HA').
  assert (HD' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.drv_consts m').
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_drv.drv_consts_keep (fst B') m m' HD); [| exact HA'].
    intros a Ha. apply MU. apply WIMG. unfold RTA_SEGTOP. lia. }
  assert (ART' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT B' m') by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.rtba_of_rtb B' m' HB' HL' HD').
  assert (ESP' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT B' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ) by exact ESP.
  assert (ELV' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT B' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) by exact ELV.
  assert (EVS' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_vsh RT B' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_vsh RT Σ) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_vsh]; rewrite EFST; reflexivity).
  assert (ECR' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_credit RT B' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_credit RT Σ) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_credit]; rewrite EFST; reflexivity).
  assert (EAL' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_allow RT B' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_allow RT Σ) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_allow]; rewrite EFST; reflexivity).
  assert (EAM' : forall mo, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ARTM RT B' mo = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ARTM RT Σ mo)
    by (intros mo; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ARTM]; rewrite EFST; reflexivity).
  assert (ECE' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT B' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT Σ) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil; rewrite EVS'; reflexivity).
  assert (EFL' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B B' FF = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B Σ FF) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.FSB_B; rewrite EFST; reflexivity).
  assert (STK' : stk psegs m' lo (bv_unsigned sp)) by exact (stk_wmonoA0 m m' lo (bv_unsigned sp) STK0 WM).
  assert (LIB' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A m').
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. apply MU. apply WIMG.
    pose proof (LIB_FP_mid _ Ha) as R. lia. }
  (* env at the post, at B' (the config's slot is the one frame out) *)
  assert (ENVS' : glXP B' c s m' O sp (Z_to_bv 64 TP_AX) lo).
  { unfold envAXS. rewrite ECE', ESP', ELV'.
    split; [exact ART'|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact LOSP|]. split; [exact SEGLO|].
    split; [exact SP0LO|]. split; [exact LOCE|]. split; [exact CEU|]. split; [exact BU|]. split; [exact INCL|].
    split; [change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT B') with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.frames_B B'); rewrite FR'; intros x Hx; exact Hx|].
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KSH_RTBA B' m' ART')|]. split; [exact SHD|]. split; [exact SHT|]. split; [exact LO8|].
    split; [exact APO|]. split; [exact APL|]. split; [exact LIVLO|]. split; [exact FFR|]. split; [exact FFLO|].
    split; [exact FFSH|]. split; [exact (SL5 _ SLOT)|]. split; [exact SPB|]. split; [exact ND|]. split; [exact ELO|].
    split; [exact FFCLS|]. split; [exact STAT|]. split; [reflexivity|]. split; [rewrite EFL'; exact EFL|].
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_allowB_RTBA B' m' ART')|]. split; [exact LIB'| exact SPB0]. }
  (* frame: every kept byte outside X is outside the write set *)
  assert (FRAME : frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) c s s m m' sp
                    ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF)).
  clear SEPS SEPA FFSH GEO1 FFR.
  { split.
    - intros a Ha K Ho.
      assert (NW : ~ (FF + 24 <= a < FF + 32)).
      { exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.outside_in_F ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF) (FF + 24) (FF + 32) a
                 ltac:(left; reflexivity) Ho). }
      assert (NX : ~ (shad FF <= a < shad FF + rta_ff_sh)).
      { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.outside_in_F ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF)
                      (shad FF) (shad FF + rta_ff_sh) a ltac:(right; left; reflexivity) Ho) as H.
        unfold rta_ff_sh in H. exact H. }
      assert (EQ : m' (wa a) = m (wa a)).
      { apply MU. rewrite wa_unsigned by exact Ha.
        destruct K as [CB|[(x & CBx & Hx & ->)|[ST|CELL]]].
        - apply WMISS; [exact NW| exact NX|]. destruct CB as [Hs|[(p & nq & Hin & Hp)|Sl]].
          + left. exact Hs.
          + right; left. exists p, nq. split; [exact Hin| exact Hp].
          + right; right; left. unfold rta_ff_size in Sl. lia.
        - apply WMISS; [| exact NX|].
          + pose proof (SXU x Hx) as (L1 & L2). destruct FFP as [(F1 & F2)|F2]; lia.
          + right; right; right. exists x. split; [| split; [exact Hx| reflexivity]].
            destruct CBx as [Hs|[(p & nq & Hin & Hp)|Sl]].
            * left. lia.
            * right; left. exists p, nq. split; [exact Hin| exact Hp].
            * right; right. unfold rta_ff_size in Sl. lia.
        - destruct ST as (p & nq & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (S1 & S2 & _).
          cbn [fst snd] in S1, S2. apply WIMG. lia.
        - exfalso. destruct CELL as ([l h] & Hiv & Hr). cbn [fst snd] in Hr.
          apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.outside_in_F ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF) l h a);
            [apply in_or_app; right; exact Hiv| exact Ho| exact Hr]. }
      split; [exact EQ|]. intros Wv. unfold wview in *. rewrite EQ. exact Wv.
    - intros a H0 HLo Hsp Hut H8 Ho Z0. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX.zshR1_transfer m m' a Z0). apply MU.
      assert (Ha : 0 <= a < UTOP) by (unfold UTOP in *; lia).
      pose proof (SXU a Ha) as (L1 & L2).
      rewrite wa_unsigned by (unfold shad, SHB, UTOP in *; Z.div_mod_to_equations; lia).
      apply WMISS.
      + destruct FFP as [(F1 & F2)|F2]; lia.
      + rewrite <- ELO in HLo. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtFsfreeKAX.shad_le_of lo a HLo) as L3. lia.
      + right; right; right. exists a. split; [left; rewrite <- ELO in HLo; exact HLo| split; [exact Ha| reflexivity]]. }
  (* the post at the new ghost *)
  clear FFSH GEO1 FFR.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_ghost step nexit silent MR RT (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret tt) s _ Σ B' ms').
  { intros c1 Hc1. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.GH_move RT Σ B' ms' c1); [exact EAL'| intros mo Hmo; rewrite EAM'; exact Hmo| exact Hc1]. }
  apply (@JM_ret step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState unit tt s _ B' ms').
  subst ms'. unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem]. cbv beta.
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists B'; exact ENVS'|].
    split; [exact FRAME|].
    split; [intros x Hx; exfalso; apply Hx; exact I|].
    exists FF. split; [reflexivity|].
    assert (FFpos : 0 < FF) by (destruct FFP as [(F1 & F2)|F2]; unfold RTA_SEGTOP in *; lia).
    assert (FFU : FF + rta_ff_size <= UTOP) by (unfold rta_ff_size in FFLO; unfold UTOP in *; lia).
    split; [unfold UTOP in FFU; lia|].
    split; [exact FFpos|]. split; [unfold UTOP in FFU; lia|]. split; [exact F32|].
    split; [split; [reflexivity| split; [lia| unfold rta_ff_size; exact FFU]]|].
    destruct (fs5_cells_v6 B' m' FF HB' FR') as (CF6 & CS6).
    split; [exact CF6|]. split; [exact CS6|]. split; [reflexivity|].
    split; [exact SEPA|]. split; [exact SEPS|].
    split; [right; unfold rta_img_hi; destruct FFP as [(F1 & F2)|F2]; unfold RTA_SEGTOP in *; lia|].
    split; [unfold rta_ff_size; destruct FFP as [(F1 & F2)|F2]; [left; lia| right; exact F2]|].
    split; [reflexivity|]. exists B'. split; [exact ART'|]. split; [exact FR'|]. rewrite EFL'. symmetry. exact EFL.
  - split; [split; [exact ENVS'| split]|].
    + rewrite ECR'. pose proof (COSTM c O A n FF m). lia.
    + rewrite ELV'. exact RM1.
    + rewrite ECE'. exact CE1.
Qed.

(** RtM2FsJK's form (decline arm kept), from the fake-only one *)
Theorem rta_fsm_AXJK :
  @RtM2FsJK.rta_fsm_specJK step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState))
    (clientAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) (ffrAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) fsstk ffreshX ffrelX ffcellsAX ffheldX glk2X cost_fm.
Proof using CE__ AR__ LAY step nexit silent MR rt_cstatic fsstk cost_fm ARTM_ms MR_mat FSTK COSTM.
  exact (RtM2FsJKF.rta_fsm_specJK_of_F step nexit silent MR RT envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState))
           (clientAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) (ffrAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) fsstk ffreshX ffrelX ffcellsAX ffheldX glk2X cost_fm
           rta_fsm_AXJKF).
Qed.
End FsmKAX.
