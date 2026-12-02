(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a FrameA FrameOccA CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NoteKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA NoteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_vnvA A_vnvAW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_dnoteA A_vnvDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnpH6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_aefXF.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.



Section StrDn.
  Context {rc : runConstT}.
  Notation mem := (word -> option byte).

  Lemma astrV_dn : forall RNG LB (m m1 m2 : mem) lo SPF F0 a s,
    astr_okV RNG m LB a s ->
    NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m1 ->
    munch [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)] m1 m2 ->
    wmono psegsAUS m m2 ->
    (forall b, In b LB -> F0 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                   + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F0) ->
    F0 mod 64 = 0 -> 0 < F0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F0 (F0 + 64) -> F0 + 64 <= ATOP ->
    ATOP + 4096 <= lo -> lo <= SPF -> SPF + 16 <= 2^47 ->
    astr_okV RNG m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB) a s.
  Proof.
    intros RNG LB m m1 m2 lo SPF F0 a s H LK FK MU WM BF F64 F0P ABK FAB LOA LOS SPH.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold astr_okV in *. cbv zeta in *.
    destruct H as ((slack & BY & PAD) & HF & IH & AH & SZ & AW & WS & RG & (cls & FA & fn & IN & FA0 & FA1)).
    set (k := (- (a + zlength s + 1)) mod 8) in *.
    assert (L0 : 0 <= zlength s) by (unfold zlength; lia).
    assert (Hk : 0 <= k < 8) by (subst k; apply Z.mod_pos_bound; lia).
    pose proof (LK _ IN) as AB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in AB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in AB, ABK.
    pose proof (BF _ IN) as BF0.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BF0.
    assert (A0 : 0 <= a) by lia.
     
    assert (LS : (Z.to_nat k <= length slack)%nat) by (unfold zlength in PAD; lia).
    set (sl := firstn (Z.to_nat k) slack).
    assert (ZSL : zlength sl = k) by (unfold sl, zlength; rewrite firstn_length_le by exact LS; lia).
    assert (BY1 : bytes_at psegsAUS m a (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl)).
    { assert (E : F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack = (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl) ++ skipn (Z.to_nat k) slack).
      { unfold sl. rewrite <- app_assoc. cbn [app]. rewrite firstn_skipn. reflexivity. }
      rewrite E in BY. exact (proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app _ _ _ _ _) BY)). }
    assert (LBY : Z.of_nat (length (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl)) = zlength s + 1 + k).
    { rewrite length_app, F_fmt_fp_lib.zb_length. cbn [length]. unfold zlength in *. lia. }
     
    assert (BY2 : bytes_at psegsAUS m1 a (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bytes_at_agreeL; [exact BY1|].
      intros x Hx. rewrite LBY in Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. apply FK; [lia|].
      left. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn).
      split; [exact IN|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      lia. }
     
    assert (BY3 : bytes_at psegsAUS m2 a (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl)).
    { eapply bytes_at_munch; [exact BY2| exact MU|]. intros i Hi.
      assert (HI : Z.of_nat i < zlength s + 1 + k) by (rewrite <- LBY; lia).
      cbn [outside]. clear - HI AB ABK BF0 FA0 FA1 F0P F64 FAB LOA LOS ALO AHI A0 L0 Hk.
      unfold shadow_of, SHB. rewrite ?Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
     
    assert (SZ1 : shz0 psegsAUS m1 a (zlength s + 1 + k)).
    { unfold shz0, u8ro in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bytes_at_agreeL; [exact SZ|].
      intros x Hx. rewrite repeat_length in Hx. unfold nshz in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (clear - L0 Hk A0; Z.div_mod_to_equations; lia).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. apply FK; [unfold SHB in *; clear - Hx AH L0 Hk A0; Z.div_mod_to_equations; lia|].
      right.
      destruct (Z_le_gt_dec (8 * (x - SHB)) a) as [CA|CA].
      - exists a. split.
        + exists cls, FA, fn. split; [exact IN| lia].
        + unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Hx CA L0 Hk A0. unfold SHB in *. Z.div_mod_to_equations. lia.
      - exists (8 * (x - SHB)). split.
        + exists cls, FA, fn. split; [exact IN|]. clear - Hx CA FA0 FA1 L0 Hk A0. unfold SHB in *. Z.div_mod_to_equations. lia.
        + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (unfold SHB in *; lia). change (2 ^ 3) with 8.
          replace (8 * (x - 2147450880)) with ((x - 2147450880) * 8) by lia. rewrite Z.div_mul by lia. lia. }
    assert (SZ2 : shz0 psegsAUS m2 a (zlength s + 1 + k)).
    { unfold shz0, u8ro in *. eapply bytes_at_munch; [exact SZ1| exact MU|]. intros i Hi.
      rewrite repeat_length in Hi. unfold nshz in Hi.
      cbn [outside]. clear - Hi AB ABK BF0 FA0 FA1 F0P F64 FAB LOA LOS ALO AHI A0 L0 Hk AH.
      unfold shadow_of, SHB in *. rewrite ?Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX m m2 a _ AW WM) as AW2.
    split; [exists sl; split; [exact BY3| rewrite ZSL; lia]|].
    split; [exact HF|]. split; [exact IH|]. split; [exact AH|]. split; [exact SZ2|]. split; [exact AW2|].
    split; [exact WS|]. split; [exact RG|].
    exists cls, FA, fn. split; [right; exact IN| lia].
  Qed.

  Lemma aargsV_dn : forall RNG LB (m m1 m2 : mem) lo SPF F0 slots args,
    aargs_okV RNG m LB slots args ->
    NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m1 ->
    munch [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)] m1 m2 ->
    wmono psegsAUS m m2 ->
    (forall b, In b LB -> F0 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                   + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F0) ->
    F0 mod 64 = 0 -> 0 < F0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F0 (F0 + 64) -> F0 + 64 <= ATOP ->
    ATOP + 4096 <= lo -> lo <= SPF -> SPF + 16 <= 2^47 ->
    aargs_okV RNG m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB) slots args.
  Proof.
    intros RNG LB m m1 m2 lo SPF F0 slots args H LK FK MU WM BF F64 F0P ABK FAB LOA LOS SPH.
    revert slots H. induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
    destruct slots as [|w slots]; cbn [aargs_okV] in H |- *; [destruct H|].
    destruct H as [Ha Hr]. split; [|exact (IH _ Hr)].
    destruct a; cbn [aarg_okV] in Ha |- *.
    1: eapply astrV_dn; eassumption.
    all: cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aarg_ok] in Ha |- *; exact Ha.
  Qed.
End StrDn.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Local Ltac vnv_rb_lits :=
  let a := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo
                                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in
  let b := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi
                                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) with a;
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) with b.
Section DnSpec.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnpH6a.vsnprintf_runH6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Lemma dsl_note_specDA : forall (RNG : footprint) L (st : PStateA) LB (m : word -> option byte)
      (SP0 lo W vA A : Z) (v : vmc) (fmt : list Z) (stw : list word) (args : list PL.parg)
      (ps : list (list Z)) (r : Z) (canary : word)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    let l := concat ps in
    let slots := [x12; x13; x14; x15; x16; x17] ++ stw in

    AddrAUS.img_hi <= lo -> ATOP + 4096 <= lo -> lo + W <= SP0 -> 17408 <= W -> (SP0 - W) mod 32 = 0 -> SP0 <= 2^47 ->
    SP0 mod 16 = 0 -> stk psegsAUS m lo SP0 -> stk_shz0 psegsAUS m SP0 W -> Callee6a.asan_win m (SP0 - W) (W - 128) ->

    mem_inv psegsAUS m -> shbase_ok psegsAUS m -> uar_on psegsAUS m -> rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m canary ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout ->
    AHEAPa L RNG (psa_m st) LB m -> NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    SP0 + 8 * zlength stw <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L -> SP0 + 8 * zlength stw <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 3 ->

    VAT psegsAUS m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    shz0 psegsAUS m vA 648 -> vA mod 8 = 0 -> AddrAUS.img_hi <= vA -> vA + 648 <= 2^47 -> amem_rng vA 648 ->
    (exists cls FA fn, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) LB
               /\ FA <= vA /\ vA + 648 <= FA + fn) ->

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.stdout_file m (psa_so st) ->
    rw_cells psegsAUS m AddrAUS.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrAUS.d_stdout)] ->
    rw_cells psegsAUS m AddrAUS.d_stdout [C8 (Z_to_bv 64 RSTDOUT)] ->
    u8ro psegsAUS m (shadow_of AddrAUS.d_stdout) [Z_to_bv 8 0] ->

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.pfx_ok RNG m ->
    bytes_at psegsAUS m SP0 (u64s stw) -> aargs_okV RNG m LB slots args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    zlength l = r -> 1 <= r <= 239 -> Forall (fun c => 0 <= c < 256) l ->
    frm0 fc ->

    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    CalleeF6a.win_shad_rng RNG (SP0 - W) (W - 128) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rrng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout ->
    rng RNG vA 648 -> rng RNG (shadow_of vA) 81 -> rng RNG (shadow_of AddrAUS.d_stdout) 1 ->
    implAM RNG (if vnote_emA v (zlength l) then stdout_fwritex psa_so set_so_psa l else mret tt) st
      (vnv_postA AI L RNG st LB lo SP0 W vA 1 v l canary m x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (Z_to_bv 64 SP0) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A)
               x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DN) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG L st LB m SP0 lo W vA A v fmt stw args ps r canary
           x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FRG fc l slots
           LOI LOA LOW W0 W32 SPH SP16 ST SZ AWS MI SHB0 UAR0 UGOT ASH SSP RCL HA LK FKR HTOP SH47 SMF0 SMF
           V WF OB OW SZV V8 VI VB VAM VBLK SOF GOT SOC SHO FMT P1 PFX BYS AA PP FPC LR RB BY FRM
           RSTK RIMG RFK WSS RRB RV RSV RSHO.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.

    set (SPF := (SP0 - 128) / 32 * 32).
    assert (SF32 : SPF mod 32 = 0) by (unfold SPF; clear; Z.div_mod_to_equations; lia).
    assert (SFB : SP0 - 144 <= SPF <= SP0 - 128) by (unfold SPF; clear - SP16; Z.div_mod_to_equations; lia).
    clearbody SPF.
    assert (ZS : 0 <= zlength stw) by (unfold zlength; lia).
    assert (HTOP0 : SP0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) by lia.
    apply implAM_from_evt.
    eapply (dn_entryA AI HSM0) with (SPF := SPF) (lo := lo) (W := W); try eassumption; try lia.
    intros m1 F0 jq j0 j1 j2 jk y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31
           MU1 GR1 FK1 MI1 ST1 SHB1 UAR1 UGOT1 SZ1 F0P F64 ABK FIN1 FIN2 HA1 SZF SWF FRC FR0 SL SAV.
    cbv beta. apply implAM_from_evt.
    assert (RF0 : rng RNG F0 64).
    { destruct RFK as (RF1 & _ & _). eapply ExecF.rng_sub; [exact RF1| lia| lia]. }
    assert (RS0 : rng RNG (shadow_of F0) 8).
    { destruct RFK as (_ & RF2 & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RF2.
      eapply ExecF.rng_sub; [exact RF2| |]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RSL : rng RNG SPF 16) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG _ LB m HA) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    assert (FAB : F0 + 64 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK. lia. }
    eapply dn_setupA; try eassumption; try lia.
    intros m2 jk1 jk2 MU2 WM2 MI2 FRC2 SHC2 SL2.
    cbv beta.

    destruct VBLK as (cls & FA & fn & INV & FV0 & FV1).
    pose proof (LK _ INV) as VAB. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VAB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in VAB.
    pose proof ABK as ABKu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABKu.
    pose proof FKR as FKRu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FKRu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.

    let sih := eval vm_compute in (shadow_of AddrAUS.img_hi) in
    assert (SF0 : sih <= shadow_of F0 /\ shadow_of F0 + 8 <= 17594332495872)
      by (clear - ABKu FAB AHI F64; rewrite ShzArithA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia);
    assert (SAF : sih <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L))
      by (clear - AF1; rewrite ShzArithA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia);
    assert (SLO : sih <= shadow_of lo)
      by (clear - LOI; rewrite ShzArithA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    assert (SSP0 : shadow_of SPF <= shadow_of SP0 /\ shadow_of SP0 <= 17594333495296).
    { clear - SFB SPH LOA ALO LOW W0. rewrite !ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SAFu : shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8 <= shadow_of SPF).
    { clear - AF2 FKRu SFB LOA LOW W0 ALO. rewrite !ShzArithA.shadow_of_div. unfold SHB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *. Z.div_mod_to_equations. lia. }
    assert (SHFK0 : shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) <= shadow_of F0
                    /\ shadow_of F0 + 8 <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                                          + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8).
    { clear - FIN1 FIN2 F64. rewrite !ShzArithA.shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
      Z.div_mod_to_equations. lia. }
    assert (F0D : forall b, In b LB -> F0 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F0).
    { intros b INB. clear - HA1 INB.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INB)) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) <> b)
        by (intro E; apply NIN; rewrite E; exact INB).
      specialize (DJ NE).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 0)) with 64 in DJ. lia. }
    pose proof (F0D _ INV) as VF0.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VF0.

    assert (MU12 : munch (vnv_entW L lo SP0 ++ [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)]) m m2).
    { eapply vnv_munch_trans; [exact MU1| exact MU2|]. intros x Hx. exact (vnv_outside_app _ _ _ Hx). }
    assert (WM1 : wmono psegsAUS m m1) by exact (ShadowKitA.wmono_grow psegsAUS _ _ GR1).
    assert (WM12 : wmono psegsAUS m m2) by (intros x Hx; apply WM2; apply WM1; exact Hx).
    assert (HW12 : Forall (fun iv => AddrAUS.img_hi <= fst iv)
                     (vnv_entW L lo SP0 ++ [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)])).
    { unfold vnv_entW. clear - LOI SLO AF1 SAF ABKu SF0 LOW W0 SFB. vnv_fall. }
    assert (RO12 : vnv_roapart (vnv_entW L lo SP0 ++ [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)])).
    { unfold vnv_roapart, vnv_entW. clear - LOI LOA ALO SLO AF1 FKRu SAF ABKu SF0 LOW W0 SFB. vnv_fall. }
    pose proof (vnv_sof_hi _ m m2 _ SOF MU12 WM12 HW12) as SOF2.
    pose proof (vnv_ssp_hi _ m m2 _ SSP MU12 WM12 HW12) as SSP2.
    assert (ASH2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv m2).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport;
        [exact ASH| exact MU12| exact WM12| exact (vnv_ashsafe_hi _ HW12)]. }
    assert (RCL2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rclean m2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout).
    { eapply vnv_rclean; [exact RCL| exact MU12| exact WM12|]. unfold vnv_entW.
      clear - LOA ALO SLO FKRu SAF ABKu SF0 LOW W0 SFB. vnv_rb_lits. vnv_fall. }
    assert (GOT2 : rw_cells psegsAUS m2 AddrAUS.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrAUS.d_stdout)]).
    { eapply rw_cells_transport; [exact GOT| exact MU12| exact WM12|]. apply vnv_dj_hi; [exact HW12|].
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (SOC2 : rw_cells psegsAUS m2 AddrAUS.d_stdout [C8 (Z_to_bv 64 RSTDOUT)]).
    { eapply rw_cells_transport; [exact SOC| exact MU12| exact WM12|]. apply vnv_dj_hi; [exact HW12|].
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (SHO2 : u8ro psegsAUS m2 (shadow_of AddrAUS.d_stdout) [Z_to_bv 8 0]).
    { unfold u8ro in *. eapply bytes_at_transport; [exact SHO| exact MU12|]. cbn [length Z.of_nat Pos.of_succ_nat].
      let s := eval cbv in (shadow_of AddrAUS.d_stdout) in change (shadow_of AddrAUS.d_stdout) with s.
      unfold vnv_entW. cbn [app disjoint_from].
      clear - LOA ALO SLO FKRu SAF ABKu SF0 LOW W0 SFB. repeat split; try exact I; lia. }
    assert (SHB2 : shbase_ok psegsAUS m2).
    { destruct SHB0 as [G0 S0]. unfold shbase_ok, A_SHGOT, A_SHVAR in *. split;
        (eapply rw_cells_transport; [eassumption| exact MU12| exact WM12|]); apply vnv_dj_hi; try exact HW12;
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    assert (UAR2 : uar_on psegsAUS m2).
    { unfold uar_on in *. unfold A_UAR in *. eapply rw_cells_transport; [exact UAR0| exact MU12| exact WM12|].
      apply vnv_dj_hi; [exact HW12|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (UGOT2 : rw_cells psegsAUS m2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)]).
    { eapply rw_cells_transport; [exact UGOT| exact MU12| exact WM12|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT.
      apply vnv_dj_hi; [exact HW12|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    assert (ST2 : stk psegsAUS m2 lo SPF) by (eapply vnv_stk_wmono; [exact ST1| exact WM2| exact LOI]).

    set (W' := SPF - (SP0 - W)).
    assert (EW : SPF - W' = SP0 - W) by (unfold W'; lia).
    assert (W'32 : W' mod 32 = 0) by (unfold W'; clear - W32 SF32; Z.div_mod_to_equations; lia).
    assert (W'B : W - 144 <= W' <= W - 128) by (unfold W'; lia).
    clearbody W'.
    assert (SZ2 : stk_shz0 psegsAUS m2 SPF W').
    { unfold stk_shz0 in *. rewrite EW.
      assert (H1 : shz0 psegsAUS m1 (SP0 - W) W') by (apply (shz0_sub psegsAUS m1 (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ1]).
      unfold shz0, u8ro in *. eapply bytes_at_munch; [exact H1| exact MU2|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (HN : Z.of_nat (nshz (SP0 - W) W') = W' / 8).
      { rewrite ShzArithA.nshz_val by lia. clear - W32 W'32. Z.div_mod_to_equations. lia. }
      assert (HI : Z.of_nat i < W' / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
      remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
      clear - HI HI0 ABKu F64 FAB ALO AHI LOA LOW W0 W32 W'32 W'B SF32 SFB SPH.
      cbn [outside]. rewrite !ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
      repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
      repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
      repeat split; try exact I; lia. }
    assert (AW2 : Callee6a.asan_win m2 (SPF - W') W').
    { rewrite EW. destruct AWS as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
      split; [clear - AMR W'B; unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
      split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *. unfold shw in *.
      eapply wr_at_transport; [exact SW| exact WM12]. }
    assert (WS2 : CalleeF6a.win_shad_rng RNG (SPF - W') W').
    { rewrite EW. clear - WSS W'B W32 SP16. unfold CalleeF6a.win_shad_rng in *. eapply ExecF.rng_sub; [exact WSS| lia|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }

    assert (HA2 : AHEAPa L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB) m2).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m1 m2 _ HA1 MU2 WM2 _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - left. left. split; lia.
      - right. left. eexists. split; [left; reflexivity|].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
      - right. right. right. right. exists 0, F0, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0).
        split; [left; reflexivity|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        change (2 ^ (6 + 0)) with 64. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
    assert (LK2 : NoteKitA.lb_ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB)).
    { intros b [<-|INB]; [| exact (LK b INB)].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. exact ABK. }
    assert (SMF2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB) 3).
    { destruct SMF as (pos & PB & NIN). exists pos. split; [exact PB|]. intros [E|IN]; [congruence| exact (NIN IN)]. }

    pose proof (vnv_fk_V LB m m1 vA v cls FA fn FK1 INV FV0 FV1 ltac:(lia) VB V) as V1.
    assert (V2 : VAT psegsAUS m2 vA v).
    { unfold VAT in *. eapply rw_cells_munch; [exact V1| exact MU2|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
      cbn [outside]. clear - Hx VF0 VAB FV0 FV1 SF0 SFB LOA ALO LOW W0. repeat split; try exact I; lia. }
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (SZV0 : u8ro psegsAUS m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81)).
    { unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV. exact SZV. }
    pose proof (vnv_fk_Vsh LB m m1 vA cls FA fn FK1 INV FV0 FV1 ltac:(lia) V8 VB SZV0) as SZV1.
    assert (SZV2 : shz0 psegsAUS m2 vA 648).
    { unfold shz0. rewrite N81. unfold shadow_of. unfold u8ro in *. eapply bytes_at_munch; [exact SZV1| exact MU2|].
      intros i Hi. rewrite repeat_length in Hi. pose proof (Nat2Z.is_nonneg i) as HI0.
      assert (HI : Z.of_nat i < 81) by lia. clear Hi. remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
      cbn [outside]. clear - HI HI0 VF0 VAB FV0 FV1 V8 F64 ABKu SF0 SFB LOA ALO LOW W0.
      rewrite !ShzArithA.shadow_of_div. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      Z.div_mod_to_equations.
      repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
      repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
      repeat split; try exact I; lia. }

    assert (FMT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok RNG m2 A fmt)
      by (eapply vnv_astr_munch; [exact FMT| exact MU12| exact WM12| exact RO12]).
    assert (AA2 : aargs_okV RNG m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB) slots args)
      by (eapply aargsV_dn; [exact AA| exact LK| exact FK1| exact MU2| exact WM12| exact F0D| exact F64| exact F0P
                           | exact ABK| exact FAB| exact LOA| lia| lia]).
    assert (PF2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.pfx_ok RNG m2).
    { clear - PFX MU12 WM12 RO12. destruct PFX as (U & (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) & WS).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_PFX in *.
      split; [| split; [| exact WS]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU12|].
        apply vnv_dj_rosh; [exact RO12| |]; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div;
          unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_PFX,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI;
          Z.div_mod_to_equations; lia.
      - split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI. repeat (split; [assumption|]).
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *. unfold shw in *.
        eapply wr_at_transport; [exact SW| exact WM12]. }

    assert (SAV2 : rw_cells psegsAUS m2 (SP0 + -112) (dn_saves x1 x8 x9 x18 x19 x20 x21 x22 ++ dn_vargs x12 x13 x14 x15 x16 x17)).
    { eapply rw_cells_munch; [exact SAV| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      clear - Hx SFB ABKu SF0 FAB LOA ALO LOW W0. repeat split; try exact I; lia. }
    assert (VAB2 : bytes_at psegsAUS m2 (SP0 + -48) (u64s slots)).
    { unfold slots. rewrite u64s_app. apply bytes_at_app. split.
      - pose proof SAV2 as SAVv.
        apply rw_cells_app in SAVv. destruct SAVv as [_ SAVv]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ dn_saves] in SAVv.
        replace (SP0 + -112 + 64) with (SP0 + -48) in SAVv by lia.
        destruct SAVv as ((_ & BA) & _). exact BA.
      - rewrite u64s_length. cbn [length]. replace (SP0 + -48 + Z.of_nat (8 * 6)) with SP0 by lia.
        eapply bytes_at_transport; [exact BYS| exact MU12|]. rewrite u64s_length.
        unfold vnv_entW. cbn [app disjoint_from]. clear - LOA ALO SLO FKRu SAF SAFu SSP0 ABKu SF0 LOW W0 SFB AF1.
        repeat split; try exact I; lia. }
    assert (ZSL : zlength slots = 6 + zlength stw) by (unfold slots, zlength; rewrite length_app; cbn [length]; lia).
    assert (RVA : rng RNG (SP0 + -48) (8 * zlength slots)) by (rewrite ZSL; eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    assert (VBLK2 : exists cls FA fn,
               In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB)
               /\ FA <= vA /\ vA + 648 <= FA + fn)
      by (exists cls, FA, fn; split; [right; exact INV| lia]).

    eapply implAM_post_evt.
    { eapply (A_vnvDA.dsl_vnote_v_specDA AI FREL RTMS HSM VSN FWR ACI_FILE ACI_BUF FFLAG RNG L st
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F0
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) :: LB)
                m2 SPF lo W' vA 1 A (SP0 + -48) v fmt slots args ps r canary); try eassumption; try lia.
      }
    intros u st' ms' POST.
    destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m5 & POST).
    destruct POST as (EMS & FRM' & MU5 & WM5 & MI5 & ST5 & SZ5 & V5 & SO5 & SS5 & HA5 & KP5).
    subst ms'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc ?ra) _ _ _ _) =>
      replace (ret_pc ra) with (Z_to_bv 64 A_DN_VRET) by (unfold A_DN_VRET; symmetry; apply ret_pc_even; [lia| reflexivity]) end.

    pose proof (FFLAG _ _ _ _ _ 0 F0 _ HA5 (or_introl eq_refl)) as (FLC & FLR & FLB & FLA & FLD & FLI & FLR1 & FLR2 & FLR3).
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in FLC.
    pose proof FLB as FLBu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FLBu.
    pose proof (FLD _ (or_intror INV)) as FLV.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FLV.
    assert (KF0 : forall a, F0 <= a < F0 + 64 -> m5 (Mem.wa a) = m2 (Mem.wa a)).
    { intros a Ha. apply KP5; [clear - Ha FAB AHI ABKu; lia| clear - Ha VF0 FV0 FV1; lia|].
      left. eexists. split; [left; reflexivity|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia. }
    assert (KS0 : forall a, shadow_of F0 <= a < shadow_of F0 + 8 -> m5 (Mem.wa a) = m2 (Mem.wa a)).
    { intros a Ha. apply KP5; [clear - Ha SF0; lia| clear - Ha SF0 VAB FV0 FV1; lia|].
      right. exists (8 * (a - SHB)). split.
      - exists 0, F0, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0). split; [left; reflexivity|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64.
        clear - Ha F64. rewrite ShzArithA.shadow_of_div in Ha. unfold SHB in *. Z.div_mod_to_equations. lia.
      - rewrite ShzArithA.shadow_of_div. unfold SHB. replace (8 * (a - 2147450880)) with ((a - 2147450880) * 8) by lia.
        rewrite Z.div_mul by lia. lia. }
    assert (HDR5 : rw_cells psegsAUS m5 F0 [C8 (Z_to_bv 64 1102416563)]).
    { pose proof (vnv_cells_mid m2 F0 [] _ _ FRC2) as H. cbn [cells_size Z.of_nat] in H. rewrite Z.add_0_r in H.
      eapply NoteKitA.rw_cells_agreeA; [exact H|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply KF0. lia. }
    assert (TL5 : rw_cells psegsAUS m5 (F0 + 56) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0))]).
    { pose proof (vnv_cells_mid m2 F0 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrAUS.a_dsl_note_3); C8 (Z_to_bv 64 A_DN); CB 8 jk1;
                                      C8 (Z_to_bv 64 (SP0 + -48)); CB 16 jk2] _ [] FRC2) as H.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H. try change (Z.of_nat 56) with 56 in H.
      eapply NoteKitA.rw_cells_agreeA; [exact H|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply KF0. lia. }
    assert (SHC5 : rw_cells psegsAUS m5 (shadow_of F0) dn_shpat).
    { eapply NoteKitA.rw_cells_agreeA; [exact SHC2|]. intros a Ha. unfold dn_shpat in Ha. cbn in Ha. apply KS0. lia. }
    assert (SAV5 : rw_cells psegsAUS m5 (SP0 + -112) (dn_saves x1 x8 x9 x18 x19 x20 x21 x22)).
    { pose proof SAV2 as SAVs. apply rw_cells_app in SAVs. destruct SAVs as [SAVs _].
      eapply rw_cells_munch; [exact SAVs| exact MU5|]. intros x Hx. unfold dn_saves in Hx. cbn in Hx.
      unfold vnv_W, vnv_entW. cbn [app outside].
      clear - Hx SFB ABKu SF0 LOA ALO LOW W0 VAB FV0 FV1 SLO FKRu SAF SAFu SSP0. repeat split; try exact I; lia. }
    assert (RQ0 : AddrAUS.img_hi <= F0) by (clear - ABKu; lia).
    assert (RQ1 : shadow_of F0 + 8 <= F0 \/ F0 + 64 <= shadow_of F0) by (clear - ABKu SF0; lia).
    assert (RQ2 : AddrAUS.img_hi <= shadow_of F0) by (clear - SF0; lia).
    assert (RQ3 : shadow_of F0 + 8 <= SPF) by (clear - SF0 ALO LOA LOW W0 SFB; lia).
    assert (RQ4 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0) by (clear - FLBu; lia).
    assert (RQ5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0 + 1 <= SPF)
      by (clear - FLA ALO LOA LOW W0 SFB; lia).
    assert (RQ6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0 + 1 <= F0
                  \/ F0 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0) by (clear - FLR1 FLR2; lia).
    assert (RQ7 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0 + 1 <= shadow_of F0
                  \/ shadow_of F0 + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0) by (clear - FLBu SF0; lia).
    assert (RQ8 : F0 + 64 <= SPF) by (clear - FAB ALO LOA LOW W0 SFB; lia).
    assert (RQ9 : SPF + 128 <= SP0) by lia.
    assert (RFM : rng RNG (SP0 - 128) 128) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    eapply (dn_relA AI FREL _ RNG L (psa_m st) LB m5 SP0 SPF F0 (Z_to_bv 64 1102416563) (Z_to_bv 8 1)
              x1 x3 (Z_to_bv 64 RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); try eassumption.
    intros m6 k0 k1 k2 c0 c1 c2 c3 c4 c5 c6 c7 k3 k4 k5 k6 MU6 GR6 MI6 HA6.
    assert (WM6 : wmono psegsAUS m5 m6) by exact (ShadowKitA.wmono_grow psegsAUS _ _ GR6).
    assert (MU26 : munch (vnv_W L lo SPF vA ++ [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8);
                                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0,
                                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0 + 1)]) m2 m6).
    { eapply vnv_munch_trans; [exact MU5| exact MU6|]. intros x Hx. exact (vnv_outside_app _ _ _ Hx). }
    pose proof (vnv_munch3 _ _ _ m1 m2 m5 m6 MU2 MU5 MU6) as MU16.
    unfold vnv_postA. cbv beta.
    exists k0, k1, k2, c0, c1, c2, c3, c4, c5, c6, c7, k3, k4, k5, k6, FR', fc', m6.
    split; [reflexivity|]. split; [exact FRM'|].
    split.
    {
      eapply vnv_munch_trans; [exact MU12| exact MU26|]. intros x Hx. unfold vnv_W in Hx |- *.
      destruct (vnv_outside_app _ _ _ Hx) as [O1 O2].
      unfold vnv_entW in O1 |- *. cbn [app outside] in O1, O2 |- *.
      clear - O1 O2 SHFK0 SSP0 FIN1 FIN2 FLR1 FLR2 LOW W0 SFB. repeat split; try exact I; lia. }
    split.
    { intros x Hx. apply WM6. apply WM5. apply WM12. exact Hx. }
    split; [exact MI6|].
    split.
    { eapply vnv_stk_wmono; [exact ST| | exact LOI]. intros x Hx. apply WM6. apply WM5. apply WM12. exact Hx. }
    split.
    {
      unfold stk_shz0 in *. rewrite EW in SZ5.
      assert (B6 : shz0 psegsAUS m6 (SP0 - W) W').
      { unfold shz0, u8ro in *. eapply bytes_at_munch; [exact SZ5| exact MU6|].
        intros i Hi. rewrite repeat_length in Hi.
        assert (HN : Z.of_nat (nshz (SP0 - W) W') = W' / 8).
        { rewrite ShzArithA.nshz_val by lia. clear - W32 W'32. Z.div_mod_to_equations. lia. }
        assert (HI : Z.of_nat i < W' / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
        remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
        clear - HI HI0 ABKu F64 FAB ALO AHI LOA LOW W0 W32 W'32 W'B SF32 SFB SPH FLBu FLA.
        cbn [outside]. rewrite !ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
      assert (T1 : shz0 psegsAUS m1 SPF (SP0 - SPF)) by (apply (shz0_sub psegsAUS m1 (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ1]).
      assert (T6 : shz0 psegsAUS m6 SPF (SP0 - SPF)).
      { unfold shz0, u8ro in *. eapply bytes_at_munch; [exact T1| exact MU16|].
        intros i Hi. rewrite repeat_length in Hi.
        assert (HN : Z.of_nat (nshz SPF (SP0 - SPF)) = (SP0 - SPF) / 8).
        { rewrite ShzArithA.nshz_val by lia. clear - SP16 SF32 SFB. Z.div_mod_to_equations. lia. }
        assert (HI : Z.of_nat i < (SP0 - SPF) / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
        remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
        unfold vnv_W, vnv_entW. cbn [app outside].
        clear - HI HI0 ABKu F64 FAB ALO AHI LOA LOW W0 SP16 SF32 SFB SPH FLBu FLA VAB FV0 FV1 FKRu AF2 AF1.
        rewrite !ShzArithA.shadow_of_div. unfold SHB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
        Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
      replace SPF with (SP0 - W + W') in T6 at 1 by lia.
      pose proof (shz0_app psegsAUS m6 (SP0 - W) W' (SP0 - SPF) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(clear - W32; Z.div_mod_to_equations; lia) ltac:(clear - EW SF32; Z.div_mod_to_equations; lia)
                    ltac:(lia) B6 T6) as A6.
      replace (W' + (SP0 - SPF)) with W in A6 by lia. exact A6. }
    split.
    {
      unfold VAT in *. eapply rw_cells_munch; [exact V5| exact MU6|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
      cbn [outside]. clear - Hx VF0 SF0 VAB FV0 FV1 FLV. repeat split; try exact I; lia. }
    split; [eapply vnv_sof_hi; [exact SO5| exact MU6| exact WM6| clear - ABKu SF0 FLBu; vnv_fall]|].
    split; [eapply vnv_ssp_hi; [exact SS5| exact MU6| exact WM6| clear - ABKu SF0 FLBu; vnv_fall]|].
    split; [exact HA6|].

    intros a Ha NV KB.
    assert (OK : outside [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 8);
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0,
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F0 + 1)] a
                 /\ outside [(SPF + 8, SPF + 16); (F0, F0 + 40); (shadow_of F0, shadow_of F0 + 8)] a).
    { destruct KB as [(b & INB & B1 & B2) | (a' & (cls' & FA' & fn' & INF & A1 & A2) & EA)].
      - pose proof (LK _ INB) as BB. pose proof (F0D _ INB) as BF. pose proof (FLD _ (or_intror INB)) as BL.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BB.
        cbn [outside]. clear - B1 B2 BB BF BL SF0 SFB LOA ALO LOW W0.
        repeat split; try exact I; lia.
      - subst a. pose proof (LK _ INF) as BB. pose proof (F0D _ INF) as BF.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BB, BF.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BB.
        cbn [outside]. clear - A1 A2 BB BF ABKu FLBu F64 SFB LOA ALO AHI LOW W0.
        rewrite !ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
    destruct OK as [O6 O2].
    rewrite (MU6 (Z_to_bv 64 a)) by (rewrite unsigned_lit by lia; exact O6).
    rewrite (KP5 a Ha NV).
    2:{ destruct KB as [(b & INB & B) | (a' & (cls' & A' & n' & INF & R) & E)].
        - left. exists b. split; [right; exact INB| exact B].
        - right. exists a'. split; [exists cls', A', n'; split; [right; exact INF| exact R]| exact E]. }
    rewrite (MU2 (Z_to_bv 64 a)) by (rewrite unsigned_lit by lia; exact O2).
    apply FK1; [exact Ha| exact KB].
  Qed.
End DnSpec.
