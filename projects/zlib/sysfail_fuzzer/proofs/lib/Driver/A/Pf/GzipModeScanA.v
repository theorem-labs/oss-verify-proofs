(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk RunConst Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenInitializeA GzipModeReadA GzipModeTableA
  GzipModeStepA GzipModeStartA GzipModeFinishA GzipModeLoopA GzipOpenStateA.
Import ListNotations.
Local Open Scope Z_scope.
Module Init := GzipOpenInitializeA.
Module Start := GzipModeStartA.
Module Loop := GzipModeLoopA.
Module Read := GzipModeReadA.
Module Step := GzipModeStepA.
Module Finish := GzipModeFinishA.
Module U := GzOpenWalkU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).
Local Abbreviation saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  (GzipOpenStateA.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

Lemma accumulate (m m1 m2 : mem) sp p :
  munch [(sp,sp+176)] m m1 -> munch [(p,p+248)] m1 m2 ->
  munch [(p,p+248);(sp,sp+176)] m m2.
Proof.
  intros frame heap. eapply munch_trans.
  - eapply munch_weaken; [|exact frame]. intros x off;cbn [outside] in *;tauto.
  - eapply munch_weaken; [|exact heap]. intros x off;cbn [outside] in *;tauto.
Qed.

Section Scan.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Variables (sp p ptr : Z) (gp tp fd path link s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32).
Local Abbreviation ev m off r := (evtF psegsAS R Q (MS r F (wz (AddrAS.f_gz_open+off)) fc None m (seg_rom psegsAS))).
Local Abbreviation stack_saved m :=
  (exists raw, rw_cells psegsAS m sp (saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
Local Abbreviation reg r ix := (LinuxProcessSemantics.Riscv.Sem.reg_get r (Z_to_bv 5 ix)).

Lemma scan m mode j0 j28 j48 j68 j104 j124 j136 l0 l8 l16 l24 l32 :
  let n := Z.of_nat (length (mode++[0])) in
  0<p -> p+248<=sp -> HIGHMEM_LO<=sp -> sp+176<=2^47 -> gz_blkA m p -> gz_fpA R p ->
  rng R sp 176 -> rng R GzipModeTableA.jt_base 312 -> mem_inv psegsAS m ->
  bytes_at psegsAS m ptr (map (Z_to_bv 8) (mode++[0])) -> Forall (fun b=>0<b<256) mode ->
  GzOpenSA.str_shA R m ptr n n -> (ptr+n<=p \/ p+248<=ptr) -> (ptr+n<=sp \/ sp+176<=ptr) ->
  rw_cells psegsAS m p (Step.state_fields gm_init j0 j28 j48 j68 j104 j124 j136) ->
  rw_cells psegsAS m sp (Init.frame p l0 l8 l16 l24 l32 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall gm m' last x1 x2 scratch,
    gz_mode_of mode=Some gm -> rw_cells psegsAS m' p (Step.state_fields gm j0 j28 j48 j68 j104 j124 j136) ->
    rw_cells psegsAS m' sp (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    munch [(p,p+248);(sp,sp+176)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    ev m' 0x3f0 (Finish.final_regs sp gp tp p last fd path gm x1 x2 scratch)) ->
  (forall m' r, gz_mode_of mode=None -> Start.releasing sp gp tp p r -> bv_unsigned (reg r 8)<=sp ->
    stack_saved m' -> munch [(p,p+248);(sp,sp+176)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    ev m' 0x648 r) ->
  ev m 0x140 (Start.entry_regs sp gp tp p ptr fd path link s0 s1 s6 s7 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6).
Proof.
  intros n positive below high top block fp stack table inv bytes body chars block_out frame_out fields frame good bad.
  pose proof block as (aligned & zero & area).
  assert (codes : Forall (fun b=>0<=b<256) (mode++[0])).
  { apply Forall_app. split; [eapply Forall_impl;[|exact body];cbn;intros;lia|repeat constructor;lia]. }
  assert (input : forall m' i c, munch [(p,p+248);(sp,sp+176)] m m' ->
      nth_error (mode++[0]) i=Some c -> Read.readable R m' (ptr+Z.of_nat i) c).
  { intros mx i c writes item. pose proof (Read.byte_at _ _ _ _ _ _ bytes codes chars item)
      as (valid & value & data & shade & read & k & check & ok).
    assert (index : (i<length (mode++[0%Z]))%nat) by (apply nth_error_Some;congruence).
    refine (conj valid (conj value (conj data (conj shade (conj _ (ex_intro _ k (conj _ ok))))))).
    - eapply Loop.keep_byte; [lia|exact writes|cbn [outside];unfold n in *;lia|exact read].
    - eapply Loop.keep_byte; [|exact writes| |exact check].
      + unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8;Z.div_mod_to_equations;lia.
      + destruct chars as (_ & legal & _). cbn [outside]. split.
        * eapply shadow_apart; [exact legal|exact area|unfold n;lia].
        * split; [eapply shadow_apart; [exact legal|right;split;assumption|unfold n;lia]|exact I]. }
  assert (block_after : forall mx, munch [(p,p+248);(sp,sp+176)] m mx -> gz_blkA mx p).
  { intros mx changes. eapply gz_blkA_munch; [lia| |exact block|exact changes].
    intros x band. cbn [outside]. unfold amem_rng in area;lia. }
  assert (flag_bound : forall g, bv_unsigned (wz (U.gm_flags g))<=sp).
  { intros g. assert (small : 0<=U.gm_flags g<=526336).
    { unfold U.gm_flags. destruct (gm_cloexec g),(gm_nonblock g);split;apply Z.leb_le;reflexivity. }
    rewrite unsigned_lit by lia. unfold HIGHMEM_LO in high;lia. }
  assert (original : stack_saved m).
  { let base:=type of frame in lazymatch base with rw_cells _ _ _ ?cs =>
      exists (cells_bytes (firstn 9 cs)); exact (rw_cells_merge _ _ _ [] (firstn 9 cs) (skipn 9 cs) frame) end. }
  destruct mode as [|c rest].
  - eapply Start.empty; first [eassumption|idtac].
    + specialize (input m O 0 (munch_refl _ _) eq_refl). now rewrite Z.add_0_r in input.
    + intros regs result frameptr. apply bad; first [reflexivity|eassumption|apply munch_refl|apply wmono_refl|idtac].
      rewrite frameptr. change (bv_unsigned (wz 0)) with 0. unfold HIGHMEM_LO in high;lia.
  - inversion body as [|? ? value rest_chars];subst. eapply Start.start; first [eassumption|idtac].
    + specialize (input m O c (munch_refl _ _) eq_refl). now rewrite Z.add_0_r in input.
    + unfold HIGHMEM_LO in high;lia.
    + intros m1 a1 scratch loops slot frame_writes writable inv1.
      assert (startwrites : munch [(p,p+248);(sp,sp+176)] m m1) by (eapply accumulate;[exact frame_writes|apply munch_refl]).
      assert (cells1 : rw_cells psegsAS m1 p (Step.state_fields gm_init j0 j28 j48 j68 j104 j124 j136)).
      { eapply rw_cells_transport; [exact fields|exact frame_writes|exact writable|cbn [disjoint_from Step.state_fields Init.fields cells_size csize];lia]. }
      assert (frame_after : forall mx, munch [(p,p+248)] m1 mx -> wmono psegsAS m1 mx ->
        rw_cells psegsAS mx sp (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
      { intros mx stores mono. eapply rw_cells_transport; [exact loops|exact stores|exact mono|cbn [disjoint_from];lia]. }
      assert (saves : forall mx, munch [(p,p+248)] m1 mx -> wmono psegsAS m1 mx -> stack_saved mx).
      { intros mx stores mono. pose proof (frame_after mx stores mono) as f.
        lazymatch type of f with rw_cells _ _ _ ?cs =>
          exists (cells_bytes (firstn 9 cs)); exact (rw_cells_merge _ _ _ [] (firstn 9 cs) (skipn 9 cs) f) end. }
      eapply Loop.loop; first [eassumption|exact (block_after _ startwrites)|idtac].
      * pose proof (input m O c (munch_refl _ _) eq_refl) as (pos & _). rewrite Z.add_0_r in pos;exact pos.
      * intros mx i ch heap_writes item. replace (ptr+1+Z.of_nat i) with (ptr+Z.of_nat (S i)) by lia.
        eapply input; [eapply accumulate;eassumption|exact item].
      * intros m2 last g x scratch' scanned cells2 stores2 mono2 inv2. pose proof (accumulate _ _ _ _ _ frame_writes stores2) as changes.
        eapply Finish.validate; first [eassumption|exact (block_after _ changes)|solve [eapply U.scan_ok_scan;[exact U.scan_ok_init|exact scanned]]|lia|idtac].
        -- intros gm mx x1 x2 fin cells3 stores3 mono3 inv3.
           assert (stores : munch [(p,p+248)] m1 mx) by (eapply munch_trans;eassumption).
           assert (mono : wmono psegsAS m1 mx) by (eapply wmono_trans;eassumption).
           eapply good; [rewrite U.gz_mode_of_fin,scanned;exact fin|exact cells3|apply frame_after;assumption|
             eapply accumulate;eassumption|eapply wmono_trans;eassumption|exact inv3].
        -- intros x1 x2 fin. apply bad; first [solve [rewrite U.gz_mode_of_fin,scanned;exact fin]|solve [unfold Start.releasing;repeat eexists]|exact changes|
             exact (saves _ stores2 mono2)|eapply wmono_trans;eassumption|eassumption|idtac].
           change (bv_unsigned (wz (U.gm_flags g))<=sp). apply flag_bound.
      * intros m2 last g x scratch' ch refused cells2 stores2 mono2 inv2. apply bad;
          first [solve [rewrite U.gz_mode_of_fin,refused;reflexivity]|solve [unfold Start.releasing; repeat eexists]|exact (saves _ stores2 mono2)|
                 eapply accumulate;eassumption|eapply wmono_trans;eassumption|eassumption|idtac].
        change (bv_unsigned (wz (U.gm_flags g))<=sp). apply flag_bound.
Qed.
End Scan.
