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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a CalleeSF6a AsanSetShF6a FrameA FrameOccA RtCellsHeapA CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NoteKitA A_minvA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA NoteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_vnvA A_vnvAW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnpH6a AsanFwrite6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_aefXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_printf_iface3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.



Section StrV.
  Context {rc : runConstT}.
  Notation mem := (word -> option byte).

  Definition astr_okV (RNG : footprint) (m : mem) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (a : Z) (s : list Z) : Prop :=
    let N := zlength s + 1 + (- (a + zlength s + 1)) mod 8 in
    (exists slack : list byte, bytes_at psegsAUS m a (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack)
                               /\ (- (a + zlength s + 1)) mod 8 <= zlength slack)
    /\ Forall (fun c => 0 < c < 256) s
    /\ AddrAUS.img_hi <= a /\ a + N <= 2^47
    /\ shz0 psegsAUS m a N /\ Callee6a.asan_win m a N
    /\ CalleeF6a.win_shad_rng RNG a N /\ rng RNG a N
    /\ (exists cls FA fn, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) LB
                          /\ FA <= a /\ a + N <= FA + fn).

   
  Definition aarg_okV (RNG : footprint) (m : mem) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (w : word) (a : PL.parg) : Prop :=
    match a with
    | PL.PA_s s => astr_okV RNG m LB (bv_unsigned w) s
    | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aarg_ok RNG m w a
    end.
  Fixpoint aargs_okV (RNG : footprint) (m : mem) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (slots : list word) (args : list PL.parg) : Prop :=
    match args with
    | [] => True
    | a :: args' => match slots with
                    | [] => False
                    | w :: slots' => aarg_okV RNG m LB w a /\ aargs_okV RNG m LB slots' args'
                    end
    end.

  

  Lemma astrV_call : forall RNG LB (m m1 m2 : mem) lo SPF F3 (w : word) s,
    astr_okV RNG m LB (bv_unsigned w) s ->
    NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m1 ->
    munch [(SPF + -128, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)] m1 m2 ->
    wmono psegsAUS m m2 ->
    (forall cls FA fn, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) LB ->
                       F3 + 512 <= FA \/ FA + fn <= F3) ->
    F3 mod 64 = 0 -> 0 < F3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F3 (F3 + 512) -> F3 + 512 <= ATOP ->
    ATOP + 4096 <= lo -> lo <= SPF + -128 -> SPF <= 2^47 ->
    arg_ok3 0 0 0 (F3 + 32) 240 RNG m2 lo (SPF + -128) 0 w (PL.PA_s s).
  Proof.
    intros RNG LB m m1 m2 lo SPF F3 w s H LK FK MU WM BF F64 F0 ABK FAB LOA LOS SPH.
    pose proof (bv_unsigned_in_range 64 w) as WR. unfold bv_modulus in WR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in WR.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold astr_okV in H. cbv zeta in H.
    set (P := bv_unsigned w) in *.
    destruct H as ((slack & BY & PAD) & HF & IH & AH & SZ & AW & WS & RG & (cls & FA & fn & IN & FA0 & FA1)).
    set (k := (- (P + zlength s + 1)) mod 8) in *.
    assert (L0 : 0 <= zlength s) by (unfold zlength; lia).
    assert (Hk : 0 <= k < 8) by (subst k; apply Z.mod_pos_bound; lia).
    pose proof (LK _ IN) as AB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in AB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in AB, ABK.
    pose proof (BF _ _ _ IN) as BF3.
     
    assert (LS : (Z.to_nat k <= length slack)%nat) by (unfold zlength in PAD; lia).
    set (sl := firstn (Z.to_nat k) slack).
    assert (ZSL : zlength sl = k) by (unfold sl, zlength; rewrite firstn_length_le by exact LS; lia).
    assert (BY1 : bytes_at psegsAUS m P (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl)).
    { assert (E : F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack = (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl) ++ skipn (Z.to_nat k) slack).
      { unfold sl. rewrite <- app_assoc. cbn [app]. rewrite firstn_skipn. reflexivity. }
      rewrite E in BY. exact (proj1 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app _ _ _ _ _) BY)). }
    assert (LBY : Z.of_nat (length (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl)) = zlength s + 1 + k).
    { rewrite length_app, F_fmt_fp_lib.zb_length. cbn [length]. unfold zlength in *. lia. }
     
    assert (BY2 : bytes_at psegsAUS m1 P (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bytes_at_agreeL; [exact BY1|].
      intros x Hx. rewrite LBY in Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. apply FK; [lia|].
      left. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn).
      split; [exact IN|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      lia. }
     
    assert (BY3 : bytes_at psegsAUS m2 P (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl)).
    { eapply bytes_at_munch; [exact BY2| exact MU|]. intros i Hi.
      assert (HI : Z.of_nat i < zlength s + 1 + k) by (rewrite <- LBY; lia).
      cbn [outside]. clear - HI AB ABK BF3 FA0 FA1 F0 F64 FAB LOA LOS ALO AHI WR L0 Hk.
      unfold shadow_of, SHB. rewrite ?Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
     
    assert (SZ1 : shz0 psegsAUS m1 P (zlength s + 1 + k)).
    { unfold shz0, u8ro in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bytes_at_agreeL; [exact SZ|].
      intros x Hx. rewrite repeat_length in Hx. unfold nshz in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (clear - L0 Hk WR; Z.div_mod_to_equations; lia).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. apply FK; [unfold SHB in *; clear - Hx AH L0 Hk WR; Z.div_mod_to_equations; lia|].
      right.
      destruct (Z_le_gt_dec (8 * (x - SHB)) P) as [CA|CA].
      - exists P. split.
        + exists cls, FA, fn. split; [exact IN| lia].
        + unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Hx CA L0 Hk WR. unfold SHB in *. Z.div_mod_to_equations. lia.
      - exists (8 * (x - SHB)). split.
        + exists cls, FA, fn. split; [exact IN|]. clear - Hx CA FA0 FA1 L0 Hk WR. unfold SHB in *. Z.div_mod_to_equations. lia.
        + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (unfold SHB in *; lia). change (2 ^ 3) with 8.
          replace (8 * (x - 2147450880)) with ((x - 2147450880) * 8) by lia. rewrite Z.div_mul by lia. lia. }
    assert (SZ2 : shz0 psegsAUS m2 P (zlength s + 1 + k)).
    { unfold shz0, u8ro in *. eapply bytes_at_munch; [exact SZ1| exact MU|]. intros i Hi.
      rewrite repeat_length in Hi. unfold nshz in Hi.
      cbn [outside]. clear - Hi AB ABK BF3 FA0 FA1 F0 F64 FAB LOA LOS ALO AHI WR L0 Hk AH.
      unfold shadow_of, SHB in *. rewrite ?Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX m m2 P _ AW WM) as AW2.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanFwrite6a.rclean_of_shz_win m2 P (zlength s + 1 + k) ltac:(lia) ltac:(lia)
                (ShadowA.shz0_shz Segs6a.s6a_segs m2 P (zlength s + 1 + k) ltac:(lia) ltac:(lia) SZ2) AW2) as (RC & _).
    cbn [arg_ok3]. change (bv_unsigned w) with P. change ((- (P + zlength s + 1)) mod 8) with k.
    exists sl. rewrite ZSL.
    split; [exact BY3|]. split; [exact HF|]. split; [lia|]. split; [lia|].
    split; [left; clear - AB FA1 LOA ALO AHI; lia|].
    split; [right; clear - AB FA0; lia|]. split; [right; lia|]. split; [right; clear - AB FA0; lia|].
    split; [lia|].
    split; [clear - BF3 FA0 FA1 L0 Hk; lia|].
    split; [exact RG|].
    exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.mkRegion P (P + (zlength s + 1 + k)) (64 * (P / 64))
              (64 * ((P + (zlength s + 1 + k) + 63) / 64))).
    split; [exact RC|].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.inreg; cbn; lia|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rrng; cbn. unfold CalleeF6a.win_shad_rng in WS. exact WS.
  Qed.

   
  Lemma astrV_len : forall RNG LB (m : mem) a s, astr_okV RNG m LB a s -> zlength s + 1 <= 2^40.
  Proof.
    intros RNG LB m a s H. unfold astr_okV in H. cbv zeta in H.
    destruct H as (_ & _ & _ & _ & _ & (_ & NB & _) & _).
    pose proof (Z.mod_pos_bound (- (a + zlength s + 1)) 8 ltac:(lia)). lia.
  Qed.

  Lemma aargsV_call : forall RNG LB (m m1 m2 : mem) lo SPF F3 slots args,
    aargs_okV RNG m LB slots args ->
    NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m1 ->
    munch [(SPF + -128, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)] m1 m2 ->
    wmono psegsAUS m m2 ->
    (forall cls FA fn, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) LB ->
                       F3 + 512 <= FA \/ FA + fn <= F3) ->
    F3 mod 64 = 0 -> 0 < F3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F3 (F3 + 512) -> F3 + 512 <= ATOP ->
    ATOP + 4096 <= lo -> lo <= SPF + -128 -> SPF <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnpH6a.aargs_okH RNG m2 (F3 + 32) 240 lo (SPF + -128) slots args.
  Proof.
    intros RNG LB m m1 m2 lo SPF F3 slots args H LK FK MU WM BF F64 F0 ABK FAB LOA LOS SPH.
    revert slots H. induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
    destruct slots as [|w slots]; cbn [aargs_okV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnpH6a.aargs_okH] in H |- *; [destruct H|].
    destruct H as [Ha Hr]. split; [|exact (IH _ Hr)].
    destruct a; cbn [aarg_okV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnpH6a.aarg_okH] in Ha |- *.
    1: split; [eapply astrV_call; eassumption | exact (astrV_len _ _ _ _ _ Ha)].
    all: cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aarg_ok] in Ha |- *; exact Ha.
  Qed.
End StrV.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Section SpecA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnpH6a.vsnprintf_runH6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Lemma dsl_vnote_v_specDA : forall (RNG : footprint) L (st : PStateA) LB (m : word -> option byte)
      (SPF lo W vA fold A VA : Z) (v : vmc) (fmt : list Z) (slots : list word) (args : list PL.parg)
      (ps : list (list Z)) (r : Z) (canary : word)
      (x1 x3 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    let l := concat ps in

    AddrAUS.img_hi <= lo -> ATOP + 4096 <= lo -> lo + W <= SPF -> 16896 <= W -> W mod 32 = 0 -> SPF <= 2^47 ->
    SPF mod 32 = 0 -> stk psegsAUS m lo SPF -> stk_shz0 psegsAUS m SPF W -> Callee6a.asan_win m (SPF - W) W ->

    mem_inv psegsAUS m -> shbase_ok psegsAUS m -> uar_on psegsAUS m -> rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m canary ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout ->
    AHEAPa L RNG (psa_m st) LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    SPF <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 3 ->

    VAT psegsAUS m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    shz0 psegsAUS m vA 648 -> vA mod 8 = 0 -> AddrAUS.img_hi <= vA -> vA + 648 <= 2^47 -> amem_rng vA 648 ->
    (exists cls FA fn, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) LB
               /\ FA <= vA /\ vA + 648 <= FA + fn) ->
    0 <= fold < 2^64 ->

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.stdout_file m (psa_so st) ->
    rw_cells psegsAUS m AddrAUS.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrAUS.d_stdout)] ->
    rw_cells psegsAUS m AddrAUS.d_stdout [C8 (Z_to_bv 64 RSTDOUT)] ->
    u8ro psegsAUS m (shadow_of AddrAUS.d_stdout) [Z_to_bv 8 0] ->

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.pfx_ok RNG m ->
    bytes_at psegsAUS m VA (u64s slots) -> aargs_okV RNG m LB slots args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    zlength l = r -> 1 <= r <= 239 -> Forall (fun c => 0 <= c < 256) l ->
    SPF <= VA -> VA + 8 * zlength slots <= 2^47 ->
    frm0 fc ->

    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    CalleeF6a.win_shad_rng RNG (SPF - W) W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rrng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout ->
    rng RNG vA 648 -> rng RNG (shadow_of vA) 81 -> rng RNG (shadow_of AddrAUS.d_stdout) 1 ->
    rng RNG VA (8 * zlength slots) ->
    implAM RNG (if vnote_emA v (zlength l) then stdout_fwritex psa_so set_so_psa l else mret tt) st
      (vnv_postA AI L RNG st LB lo SPF W vA fold v l canary m x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 fold) (Z_to_bv 64 A)
               (Z_to_bv 64 VA) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DSL_VNOTE_V) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG L st LB m SPF lo W vA fold A VA v fmt slots args ps r canary
           x1 x3 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FRG fc l
           LOI LOA LOW W0 W32 SPH SP32 ST SZ AWS MI SHB0 UAR0 UGOT ASH SSP RCL HA LK FKR HTOP SMF
           V WF OB OW SZV V8 VI VB VAM VBLK FO SOF GOT SOC SHO FMT P1 PFX VAA AA PP FPC LR RB BY VAL VAH FRM
           RSTK RIMG RFK WSS RRB RV RSV RSHO RVA.
    apply implAM_from_evt.
    eapply (vnv_entryA AI HSM) with (lo := lo) (W := W); try eassumption; try lia.
    intros m1 F3 jr j0 j1 j2 jk y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31
           MU1 GR1 FK1 MI1 ST1 SHB1 UAR1 UGOT1 SZ1 F0 F64 ABK FIN1 FIN2 HA1 SZF SWF FRC FRA.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (FAB : F3 + 512 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK. lia. }
    assert (RF3 : rng RNG F3 512).
    { destruct RFK as (RF1 & _ & _). eapply ExecF.rng_sub; [exact RF1| lia| lia]. }
    assert (RS3 : rng RNG (shadow_of F3) 64).
    { destruct RFK as (_ & RF2 & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RF2.
      eapply ExecF.rng_sub; [exact RF2| |]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RFM : rng RNG (SPF - 128) 128) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    cbv beta. apply implAM_from_evt.
    eapply vnv_setupA; try eassumption; try lia.
    intros m2 jr' a4 a5 a6 a7 t0 t1 t2 MU2 WM2 MI2 FRC2 SHC2 FRA2.
    cbv beta. apply implAM_from_evt.
    eapply (rw_cells_cb_split psegsAUS m2 F3 _ _ 32 240) in FRC2; [| reflexivity| reflexivity].
    cbn in FRC2.
    pose proof (vnv_cells_mid m2 F3 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrAUS.a_dsl_vnote_v_3); C8 (Z_to_bv 64 A_DSL_VNOTE_V); CB 8 (firstn 8 jk)] _ _ FRC2) as LND.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in LND.
    change (Z.of_nat 32) with 32 in LND.

    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG _ LB m HA) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    assert (MU12 : munch (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)]) m m2).
    { eapply vnv_munch_trans; [exact MU1| exact MU2|]. intros x Hx. unfold vnv_entW in *. cbn [app outside] in Hx |- *. lia. }
    assert (WM12 : wmono psegsAUS m m2) by (intros x Hx; apply WM2; apply (ShadowKitA.wmono_grow psegsAUS _ _ GR1); exact Hx).
    pose proof (vnv_roapart_entW L lo SPF F3 LOA ltac:(lia) SPH AF1 FKR ABK) as RO12.
    assert (GOT2 : rw_cells psegsAUS m2 AddrAUS.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrAUS.d_stdout)]).
    { eapply rw_cells_transport; [exact GOT| exact MU12| exact WM12|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
      eapply vnv_dj_entW_img; [exact LOA| lia| exact SPH| lia| lia| lia| exact FKR| exact ABK]. }
    assert (SOC2 : rw_cells psegsAUS m2 AddrAUS.d_stdout [C8 (Z_to_bv 64 RSTDOUT)]).
    { eapply rw_cells_transport; [exact SOC| exact MU12| exact WM12|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
      eapply vnv_dj_entW_img; [exact LOA| lia| exact SPH| lia| lia| lia| exact FKR| exact ABK]. }
    assert (SHO2 : u8ro psegsAUS m2 (shadow_of AddrAUS.d_stdout) [Z_to_bv 8 0]).
    { unfold u8ro in *. eapply bytes_at_transport; [exact SHO| exact MU12|]. cbn [length Z.of_nat Pos.of_succ_nat].
      change (shadow_of AddrAUS.d_stdout) with (AddrAUS.d_stdout / 8 + 2147450880).
      eapply vnv_dj_entW_sho; [exact LOA| lia| exact SPH| reflexivity| reflexivity| exact FKR| exact ABK]. }
    assert (AS2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv m2).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU12| exact WM12|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe.
      repeat match goal with |- _ /\ _ => split end;
        (eapply vnv_dj_entW_img; [exact LOA| lia| exact SPH| lia| lia| lia| exact FKR| exact ABK]). }
    assert (WD : CalleeF6a.win_shad_rng RNG (F3 + 32) 240).
    { clear - RS3 F64 F0 FAB AHI. unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact RS3| |];
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (WS2 : CalleeF6a.win_shad_rng RNG (SPF + -128 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK)
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK).
    { clear - WSS W0 LOW SPH SP32 W32 LOA. unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK in *.
      eapply ExecF.rng_sub; [exact WSS| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (SZ2 : stk_shz0 psegsAUS m2 (SPF + -128) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK).
    { clear - SZ1 MU2 W0 LOW SPH SP32 W32 LOA FAB ALO AHI F0 ABK.
      unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK in *.
      assert (H1 : shz0 psegsAUS m1 (SPF + -128 - 16384) 16384)
        by (apply (shz0_sub psegsAUS m1 (SPF - W) W); [lia| lia| lia| lia| lia| exact SZ1]).
      unfold shz0, u8ro in *. eapply bytes_at_munch; [exact H1| exact MU2|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (HN : Z.of_nat (nshz (SPF + -128 - 16384) 16384) = 2048).
      { rewrite ShzArithA.nshz_val by lia. Z.div_mod_to_equations. lia. }
      assert (HI : Z.of_nat i < 2048) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN. cbn [outside].
      remember (Z.of_nat i) as zi eqn:EZI. clear EZI i. clear - HI HI0 FAB ALO AHI LOA LOW W0 SPH SP32 F0 ABK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK.
      rewrite !ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
      repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
      repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
      repeat split; try exact I.
      all: lia. }
    assert (AW2 : Callee6a.asan_win m2 (SPF + -128 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK)
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK).
    { clear - AWS WM12 W0 LOW SPH LOA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK.
      destruct AWS as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
      split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
      split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *. unfold shw in *.
      eapply wr_at_transport; [exact SW| exact WM12]. }
    assert (AWD : Callee6a.asan_win m2 (F3 + 32) 240).
    { clear - SWF WM2 ABK F64 F0 FAB AHI. split.
      { unfold amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, SHB, HIGHMEM_LO in *. lia. }
      split; [lia|]. exists F3, (F3 + 320).
      split; [exact F64|]. split; [clear - F64; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
      replace (F3 + 320 - F3) with 320 by lia.
      assert (SW3 : shw psegsAUS m1 F3 320) by (eapply ShadowKitA.shw_sub; [| | | | | exact SWF]; lia).
      unfold shw in *. eapply wr_at_transport; [exact SW3| exact WM2]. }
    assert (PF2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.pfx_ok RNG m2).
    { clear - PFX MU12 WM12 RO12. destruct PFX as (U & (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) & WS).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_PFX in *.
      split; [| split; [| exact WS]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU12|].
        apply vnv_dj_rosh; [exact RO12| |]; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_PFX;
          Z.div_mod_to_equations; lia.
      - split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI. repeat (split; [assumption|]).
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *. unfold shw in *.
        eapply wr_at_transport; [exact SW| exact WM12]. }
    assert (SS2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m2 canary).
    { pose proof SSP as [SG1 SG2]. split; (eapply rw_cells_transport; [eassumption| exact MU12| exact WM12|]);
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard;
        (eapply vnv_dj_entW_img; [exact LOA| lia| exact SPH| lia| lia| lia| exact FKR| exact ABK]). }
    assert (BLK3 : forall cls FA fn,
              In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) LB -> F3 + 512 <= FA \/ FA + fn <= F3).
    { intros cls0 FA0 fn0 INV0.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INV0)) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3)
                   <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls0) FA0 fn0)
        by (intro E; apply NIN; rewrite E; exact INV0).
      specialize (DJ NE). cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 3)) with 512 in DJ. lia. }
    assert (AAH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnpH6a.aargs_okH RNG m2 (F3 + 32) 240 lo (SPF + -128) slots args).
    { eapply aargsV_call; [exact AA| exact LK| exact FK1| exact MU2| exact WM12| exact BLK3| exact F64| exact F0| exact ABK
                          | exact FAB| exact LOA| lia| exact SPH]. }
    eapply evtF_cut.
    { eapply (VSN RNG) with (D := F3 + 32) (n := 240) (A := A) (VA := VA) (lo := lo) (fmt := fmt) (slots := slots)
        (args := args) (ps := ps) (r := r) (canary := canary); rewrite ?unsigned_lit by lia; try reflexivity; try eassumption; try lia.
      all: try (eapply vnv_astr_munch; [exact FMT| exact MU12| exact WM12| exact RO12]).
      all: try (exact AAH).
      all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.VSN6A_STK; lia).
      all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK; lia).
      all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia).
      all: try (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
      all: try (eapply ExecF.rng_sub; [exact RF3| lia| lia]).
      all: try (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|]; cbn [disjoint_from];
                unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      all: try (apply shz0_shz; [lia| lia|]; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
                eapply vnv_line_shz0; [lia| clear - F64; Z.div_mod_to_equations; lia| lia| exact SHC2]).
      all: try (change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS; eapply bytes_at_transport; [exact VAA| exact MU12|];
                eapply vnv_dj_entW_above; [exact LOA| lia| exact SPH| exact VAL| unfold zlength; lia| exact FKR| exact ABK]). }
    intros ms3 POST3.
    destruct POST3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc3 & junk3 & m3 & POST3).
    cbv zeta in POST3. destruct POST3 as (EMS3 & MU3 & WM3 & MI3 & FRM3 & FRG3 & ST3 & SSP3 & RW3).
    subst ms3.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in *.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in MU3, ST3 by lia.

    subst r. change (concat ps) with l in RW3.
    assert (KL : Z.min (zlength l) (240 - 1) = zlength l) by lia. rewrite KL in RW3.
    rewrite firstn_all2 in RW3 by (unfold zlength in *; lia).
    assert (LN3 : rw_cells psegsAUS m3 (F3 + 32) (map (fun c => C1 (Z_to_bv 8 c)) l)).
    { pose proof RW3 as RW3a.
      change (rw_cells psegsAUS m3 (F3 + 32) ([CB (Z.to_nat (zlength l)) (F_fmt_fp_lib.zb l)]
                ++ [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - zlength l)) junk3])) in RW3a.
      apply rw_cells_app in RW3a.
      eapply vnv_cells_c1. exact (proj1 RW3a). }

    destruct VBLK as (cls & FA & fn & INV & FV0 & FV1).
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (SZV0 : u8ro psegsAUS m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81)).
    { unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV. exact SZV. }
    pose proof (vnv_fk_V LB m m1 vA v cls FA fn FK1 INV FV0 FV1 ltac:(lia) VB V) as V1.
    pose proof (vnv_fk_Vsh LB m m1 vA cls FA fn FK1 INV FV0 FV1 ltac:(lia) V8 VB SZV0) as SZV1.
    assert (VF3 : F3 + 512 <= vA \/ vA + 648 <= F3).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INV)) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3)
                   <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn)
        by (intro E; apply NIN; rewrite E; exact INV).
      specialize (DJ NE). cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 3)) with 512 in DJ. lia. }
    pose proof (LK _ INV) as VAB. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VAB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in VAB.
    assert (MU23 : munch ([(SPF + -128, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)] ++ [(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)]) m1 m3).
    { eapply vnv_munch_trans; [exact MU2| exact MU3|]. intros x Hx. cbn [app outside] in Hx |- *. lia. }
    assert (V3 : VAT psegsAUS m3 vA v).
    { unfold VAT in *. eapply rw_cells_munch; [exact V1| exact MU23|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
      cbn [app outside]. unfold shadow_of, SHB. rewrite ?Z.shiftr_div_pow2 by lia. try change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (SZV3 : u8ro psegsAUS m3 (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK.
      unfold u8ro in *. eapply bytes_at_munch; [exact SZV1| exact MU23|]. intros i Hi. rewrite repeat_length in Hi.
      cbn [app outside]. unfold shadow_of, SHB. rewrite ?Z.shiftr_div_pow2 by lia. try change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    eapply vnv_minA; [lia|]. intros y10. cbv beta. apply implAM_from_evt.
    assert (RLN : rng RNG (F3 + 32) 240) by (eapply ExecF.rng_sub; [exact RF3| lia| lia]).
    assert (F3I : AddrAUS.img_hi <= F3) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK; lia).

    assert (OUT3 : forall x, shadow_of F3 <= x < shadow_of F3 + 64 -> outside [(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)] x).
    { intros x Hx. cbn [outside].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK. unfold shadow_of, SHB in *. rewrite ?Z.shiftr_div_pow2 in * by lia. try change (2 ^ 3) with 8 in *.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (SHF3 : rw_cells psegsAUS m3 (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20)).
    { eapply rw_cells_munch; [exact SHC2| exact MU3|]. intros x Hx. apply OUT3. unfold vnv_shpat in Hx. cbn in Hx. lia. }
    assert (SZL3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m3 (F3 + 32) (zlength l)).
    { apply shz0_shz; [lia| lia|].
      apply (shz0_sub psegsAUS m3 (F3 + 32) 240); [lia| lia| lia| lia| lia|].
      eapply vnv_line_shz0; [lia| clear - F64; Z.div_mod_to_equations; lia| lia| exact SHF3]. }
    assert (ST3' : stk psegsAUS m3 lo (SPF + -128)).
    { eapply vnv_stk_wmono; [exact ST1| | exact LOI]. intros x Hx. apply WM3. apply WM2. exact Hx. }
    assert (SHB3 : shbase_ok psegsAUS m3).
    { assert (SFe : AddrAUS.img_hi <= shadow_of F3)
        by (clear - F0; rewrite ShzArithA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      assert (HW23 : Forall (fun iv => AddrAUS.img_hi <= fst iv)
                ([(SPF + -128, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)] ++ [(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)]))
        by (clear - LOI F3I SFe LOW W0; vnv_fall).
      assert (WM13 : wmono psegsAUS m1 m3) by (intros x Hx; apply WM3; apply WM2; exact Hx).
      split.
      - eapply rw_cells_transport; [exact (proj1 SHB1)| exact MU23| exact WM13|].
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        apply vnv_dj_hi; [exact HW23| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT; lia].
      - eapply rw_cells_transport; [exact (proj2 SHB1)| exact MU23| exact WM13|].
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        apply vnv_dj_hi; [exact HW23| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR; lia]. }
    assert (RST3 : rng RNG lo (SPF + -128 - lo)) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    assert (RLS3 : rng RNG (shadow_of (F3 + 32)) (Z.of_nat (nshz (F3 + 32) (zlength l)))).
    { eapply ExecF.rng_sub; [exact RS3| |]; rewrite ?ShzArithA.nshz_val by lia; rewrite !ShzArithA.shadow_of_div;
        clear - F64 F0 RB; Z.div_mod_to_equations; lia. }
    eapply vnv_cntA with (lo := lo); try eassumption; try lia.
    intros m4 z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 V4 MU4 WM4 MI4 LN4 SZV4.
    cbv beta. apply implAM_from_evt.

    assert (MU34 : munch ([(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)] ++ [(vA + 144, vA + 168)]) m2 m4).
    { eapply vnv_munch_trans; [exact MU3| exact MU4|]. intros x Hx. cbn [app outside] in Hx |- *. lia. }
    assert (WM24 : wmono psegsAUS m2 m4) by (intros x Hx; apply WM4; apply WM3; exact Hx).
    assert (GOT4 : rw_cells psegsAUS m4 AddrAUS.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrAUS.d_stdout)]).
    { eapply rw_cells_munch; [exact GOT2| exact MU34|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      cbn [app outside]. repeat split; try exact I; lia. }
    assert (SOC4 : rw_cells psegsAUS m4 AddrAUS.d_stdout [C8 (Z_to_bv 64 RSTDOUT)]).
    { eapply rw_cells_munch; [exact SOC2| exact MU34|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      cbn [app outside]. repeat split; try exact I; lia. }
    assert (SHO4 : u8ro psegsAUS m4 (shadow_of AddrAUS.d_stdout) [Z_to_bv 8 0]).
    { unfold u8ro in *. eapply bytes_at_munch; [exact SHO2| exact MU34|]. intros i Hi. cbn [length] in Hi.
      change (shadow_of AddrAUS.d_stdout) with (AddrAUS.d_stdout / 8 + 2147450880). cbn [app outside].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK.
      pose proof (ShzArithA.div8_bounds AddrAUS.d_stdout).
      repeat split; try exact I; lia. }
    assert (WF1 : vmc_wf (set_out v (mv_out_bytes v + zlength l) (mv_out_written v)
                            (if fold =? 0 then mv_digest v else DslBytes.fnv_fold (mv_digest v) l))).
    { pose proof (wf_out_bytes v WF) as R1. pose proof (wf_out_written v WF) as R2. pose proof (wf_digest v WF) as R4.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.set_out_wf; [exact WF| unfold zu64 in *; lia| exact R2|].
      destruct (fold =? 0); [exact R4|]. unfold zu64 in *. apply KitFacts.fnv_fold_range. exact R4. }

    assert (MU14 : munch (([(SPF + -128, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)] ++ [(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)])
                          ++ [(vA + 144, vA + 168)]) m1 m4).
    { eapply vnv_munch_trans; [exact MU23| exact MU4|]. intros x Hx. cbn [app outside] in Hx |- *. lia. }
    assert (WM14 : wmono psegsAUS m1 m4) by (intros x Hx; apply WM4; apply WM3; apply WM2; exact Hx).
    assert (HA4 : AHEAPa L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) :: LB) m4).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m1 m4 _ HA1 MU14 WM14 _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range.
      cbn [app]. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - left. left. split; lia.
      - right. left. eexists. split; [left; reflexivity|].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 3)) with 512. lia.
      - right. right. right. right. exists 3, F3, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3).
        split; [left; reflexivity|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        change (2 ^ (6 + 3)) with 512. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
      - left. left. split; lia.
      - right. left. eexists. split; [left; reflexivity|].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 3)) with 512. lia.
      - right. left. eexists. split; [right; exact INV|].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. lia. }

    pose proof (FFLAG _ _ _ _ _ 3 F3 _ HA4 (or_introl eq_refl)) as (FLC & FLR & FLB & FLA & FLD & FLI & FLR1 & FLR2 & FLR3).
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in FLC.
    pose proof (vnv_cells_mid m2 F3 [] _ _ FRC2) as HDR2. cbn [cells_size Z.of_nat] in HDR2. rewrite Z.add_0_r in HDR2.
    pose proof (vnv_cells_mid m2 F3 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrAUS.a_dsl_vnote_v_3); C8 (Z_to_bv 64 A_DSL_VNOTE_V);
                                     CB 8 (firstn 8 jk); CB 240 (firstn 240 (skipn 8 jk)); CB 232 (skipn 248 jk)] _ [] FRC2) as TL2.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in TL2. change (Z.of_nat 504) with 504 in TL2.
    assert (SH2 : rw_cells psegsAUS m2 (shadow_of F3) vnv_shpat) by (apply rw_cells_app in SHC2; exact (proj1 SHC2)).
    assert (SV2 : rw_cells psegsAUS m2 (SPF + -96) (vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)).
    { change (rw_cells psegsAUS m2 (SPF + -128) ([C8 (Z_to_bv 64 0); CB 16 jr'; C8 (Z_to_bv 64 F3)]
                ++ vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)) in FRA2.
      apply rw_cells_app in FRA2. destruct FRA2 as [_ FRA2]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRA2.
      replace (SPF + -96) with (SPF + -128 + 32) by lia. exact FRA2. }
    assert (OUT34 : forall x, F3 <= x < F3 + 32 \/ F3 + 272 <= x < F3 + 512 \/ shadow_of F3 <= x < shadow_of F3 + 64
                              \/ SPF + -128 <= x < SPF -> outside ([(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)] ++ [(vA + 144, vA + 168)]) x).
    { intros x Hx. cbn [app outside].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK. unfold shadow_of, SHB in *. rewrite ?Z.shiftr_div_pow2 in * by lia. try change (2 ^ 3) with 8 in *.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (HDR4 : rw_cells psegsAUS m4 F3 [C8 (Z_to_bv 64 1102416563)])
      by (eapply rw_cells_munch; [exact HDR2| exact MU34| intros x Hx; apply OUT34; cbn in Hx; lia]).
    assert (TL4 : rw_cells psegsAUS m4 (F3 + 504) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3))])
      by (eapply rw_cells_munch; [exact TL2| exact MU34| intros x Hx; apply OUT34; cbn in Hx; lia]).
    assert (SH4 : rw_cells psegsAUS m4 (shadow_of F3) vnv_shpat).
    { eapply rw_cells_munch; [exact SH2| exact MU34|]. intros x Hx. apply OUT34. unfold vnv_shpat in Hx. cbn in Hx. lia. }
    assert (SHF4 : rw_cells psegsAUS m4 (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20)).
    { eapply rw_cells_munch; [exact SHC2| exact MU34|]. intros x Hx. apply OUT34. unfold vnv_shpat in Hx. cbn in Hx. lia. }
    assert (SV4 : rw_cells psegsAUS m4 (SPF + -96) (vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)).
    { eapply rw_cells_munch; [exact SV2| exact MU34|]. intros x Hx. apply OUT34. unfold vnv_saves in Hx. cbn in Hx. lia. }
    assert (MAP4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m4 (shadow_of F3) 64).
    { intros x Hx. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.cells_someA m4 (shadow_of F3)); [exact SHF4| unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; lia|].
      unfold vnv_shpat. cbn. lia. }

    pose proof ABK as ABKu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABKu.
    pose proof FKR as FKRu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FKRu.
    pose proof FLB as FLBu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FLBu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.
    assert (SF3 : (AddrAUS.img_hi / 8 + 2147450880) <= shadow_of F3 /\ shadow_of F3 + 64 <= 17594332495872).
    { clear - F3I FAB AHI F64. rewrite ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SAF : (AddrAUS.img_hi / 8 + 2147450880) <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)).
    { clear - AF1. rewrite ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SLO : (AddrAUS.img_hi / 8 + 2147450880) <= shadow_of lo).
    { clear - LOI. rewrite ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SHFK : shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) <= shadow_of F3
                   /\ shadow_of F3 + 64 <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                                           + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8).
    { clear - FIN1 FIN2 F64. rewrite !ShzArithA.shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
      Z.div_mod_to_equations. lia. }
    pose proof (FLD _ (or_intror INV)) as FLV.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FLV.
    assert (F3D : forall b, In b LB -> F3 + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F3).
    { intros b INB. clear - HA1 INB.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INB)) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) <> b)
        by (intro E; apply NIN; rewrite E; exact INB).
      specialize (DJ NE).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 3)) with 512 in DJ. lia. }

    assert (HW12 : Forall (fun iv => AddrAUS.img_hi <= fst iv) (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)])).
    { unfold vnv_entW. clear - LOI SLO AF1 SAF F3I SF3. vnv_fall. }
    assert (HW34 : Forall (fun iv => AddrAUS.img_hi <= fst iv) ([(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)] ++ [(vA + 144, vA + 168)])).
    { clear - LOI F3I VI. vnv_fall. }
    assert (SOF4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.stdout_file m4 (psa_so st)).
    { eapply vnv_sof_hi; [| exact MU34| exact WM24| exact HW34]. eapply vnv_sof_hi; [exact SOF| exact MU12| exact WM12| exact HW12]. }
    assert (SSP4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m4 canary).
    { eapply vnv_ssp_hi; [exact SSP3| exact MU4| exact WM4|]. clear - VI LOI LOW W0. vnv_fall. }

    assert (REL : forall (st' : PStateA) (mr : word -> option byte)
                    (r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r20 r21 r22 r23 r24 r26 r28 r29 r30 r31 : word),
        munch [(vA + 152, vA + 160); (lo, SPF + -128); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m4 mr ->
        wmono psegsAUS m4 mr -> mem_inv psegsAUS mr ->
        VAT psegsAUS mr vA (vnote_vmcA fold v l (vnote_emA v (zlength l))) ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.stdout_file mr (psa_so st') ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells mr canary ->
        evtF psegsAUS RNG (vnv_postA AI L RNG st LB lo SPF W vA fold v l canary m x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 tt st')
          (MS (mkR r1 (Z_to_bv 64 (SPF + -128)) x3 (Z_to_bv 64 RATP_A) r5 r6 r7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -128))
                   r10 r11 r12 r13 r14 r15 r16 r17 (Z_to_bv 64 (shadow_of F3)) (Z_to_bv 64 F3) r20 r21 r22 r23 r24
                   (Z_to_bv 64 F3) r26 x27 r28 r29 r30 r31)
              Ft (Z_to_bv 64 A_VNV_REL) fc3 None mr (seg_rom psegsAUS))).
    { intros st' mr r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r20 r21 r22 r23 r24 r26 r28 r29 r30 r31 MUr WMr MIr Vr SOr SSr.

      assert (HAr : AHEAPa L RNG (psa_m st)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 3) F3
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 3) :: LB) mr).
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m4 mr _ HA4 MUr WMr _).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
        - right. left. eexists. split; [right; exact INV|].
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. lia.
        - left. left. split; lia.
        - left. right. left. destruct ACI_FILE as (iv & IN & L1 & L2). exists iv. split; [exact IN|]. lia.
        - left. right. left. destruct ACI_BUF as (iv & IN & L1 & L2). exists iv. split; [exact IN|]. lia. }

      assert (OUTr : forall x, F3 <= x < F3 + 512 \/ shadow_of F3 <= x < shadow_of F3 + 64 \/ SPF + -128 <= x < SPF
                               \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 <= x
                                  < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 ->
                     outside [(vA + 152, vA + 160); (lo, SPF + -128); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] x).
      { intros x Hx. cbn [outside].
        clear - Hx ABKu SF3 VAB FV0 FV1 VF3 FLBu FLA FLV LOA ALO FAB LOW W0.
        repeat split; try exact I; lia. }
      assert (HDRr : rw_cells psegsAUS mr F3 [C8 (Z_to_bv 64 1102416563)])
        by (eapply rw_cells_munch; [exact HDR4| exact MUr| intros x Hx; apply OUTr; cbn in Hx; lia]).
      assert (TLr : rw_cells psegsAUS mr (F3 + 504) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3))])
        by (eapply rw_cells_munch; [exact TL4| exact MUr| intros x Hx; apply OUTr; cbn in Hx; lia]).
      assert (FLCr : rw_cells psegsAUS mr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) [C1 (Z_to_bv 8 1)]).
      { eapply rw_cells_munch; [exact FLC| exact MUr|]. intros x Hx. apply OUTr.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia. }
      assert (SHr : rw_cells psegsAUS mr (shadow_of F3) vnv_shpat).
      { eapply rw_cells_munch; [exact SH4| exact MUr|]. intros x Hx. apply OUTr. unfold vnv_shpat in Hx. cbn in Hx. lia. }
      assert (SHFr : rw_cells psegsAUS mr (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20)).
      { eapply rw_cells_munch; [exact SHF4| exact MUr|]. intros x Hx. apply OUTr. unfold vnv_shpat in Hx. cbn in Hx. lia. }
      assert (SVr : rw_cells psegsAUS mr (SPF + -96) (vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)).
      { eapply rw_cells_munch; [exact SV4| exact MUr|]. intros x Hx. apply OUTr. unfold vnv_saves in Hx. cbn in Hx. lia. }
      assert (MAPr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mr (shadow_of F3) 64).
      { intros x Hx. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.cells_someA mr (shadow_of F3)); [exact SHFr| unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; lia|].
        unfold vnv_shpat. cbn. lia. }
      assert (RQ1 : F3 + 512 <= SPF - 128) by (clear - FAB ALO LOA LOW W0; lia).
      assert (RQ2 : shadow_of F3 + 64 <= F3 \/ F3 + 512 <= shadow_of F3) by (clear - ABKu SF3; lia).
      assert (RQ3 : AddrAUS.img_hi <= shadow_of F3) by (clear - SF3; lia).
      assert (RQ4 : shadow_of F3 + 64 <= SPF - 128) by (clear - SF3 ALO LOA LOW W0; lia).
      assert (RQ5 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLBu; lia).
      assert (RQ6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= SPF - 128)
        by (clear - FLA ALO LOA LOW W0; lia).
      assert (RQ7 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= F3
                   \/ F3 + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLR1 FLR2; lia).
      assert (RQ8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3 + 1 <= shadow_of F3
                   \/ shadow_of F3 + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLBu SF3; lia).
      eapply (vnv_relA AI FREL RTMS _ RNG L (psa_m st) LB mr SPF F3 (Z_to_bv 64 1102416563) (Z_to_bv 8 1)
                x1 x3 (Z_to_bv 64 RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); try eassumption.
      intros m5 k0 k1 k2 c0 c1 c2 c3 c4 c5 c6 c7 k3 k4 k5 k6 MU5 GR5 MI5 HA5.
      assert (WM5 : wmono psegsAUS mr m5) by exact (ShadowKitA.wmono_grow psegsAUS _ _ GR5).
      pose proof (vnv_munch3 _ _ _ m1 m4 mr m5 MU14 MUr MU5) as MU15.
      unfold vnv_postA. cbv beta.
      exists k0, k1, k2, c0, c1, c2, c3, c4, c5, c6, c7, k3, k4, k5, k6, Ft, fc3, m5.
      split; [reflexivity|]. split; [exact FRM3|].
      split.
      {
        eapply vnv_munch_trans; [exact MU1| exact MU15|]. intros x Hx. unfold vnv_W in Hx.
        destruct (vnv_outside_app _ _ _ Hx) as [O1 O2]. split; [exact O1|].
        unfold vnv_entW in O1. cbn [app outside] in O1, O2 |- *.
        clear - O1 O2 SHFK FIN1 FIN2 FLR1 FLR2 LOW W0. repeat split; try exact I; lia. }
      split.
      { intros x Hx. apply (ShadowKitA.wmono_grow psegsAUS _ _ GR5). apply WMr. apply WM24. apply WM12. exact Hx. }
      split; [exact MI5|].
      split.
      { eapply vnv_stk_wmono; [exact ST| | exact LOI].
        intros x Hx. apply (ShadowKitA.wmono_grow psegsAUS _ _ GR5). apply WMr. apply WM24. apply WM12. exact Hx. }
      split.
      {
        clear - SZ1 MU15 LOA ALO AHI LOW W0 W32 SPH SP32 ABKu F64 FAB VAB FV0 FV1 FLBu FLA.
        unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_munch; [exact SZ1| exact MU15|].
        intros i Hi. rewrite repeat_length in Hi.
        assert (HN : Z.of_nat (nshz (SPF - W) W) = W / 8).
        { rewrite ShzArithA.nshz_val by lia. Z.div_mod_to_equations. lia. }
        assert (HI : Z.of_nat i < W / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
        remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
        cbn [app outside]. rewrite !ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
      split.
      {
        unfold VAT in *. eapply rw_cells_munch; [exact Vr| exact MU5|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
        cbn [outside]. clear - Hx VF3 SF3 VAB FV0 FV1 FLV. repeat split; try exact I; lia. }
      split; [eapply vnv_sof_hi; [exact SOr| exact MU5| exact WM5| clear - ABKu SF3 FLBu; vnv_fall]|].
      split; [eapply vnv_ssp_hi; [exact SSr| exact MU5| exact WM5| clear - ABKu SF3 FLBu; vnv_fall]|].
      split; [exact HA5|].

      intros a Ha NV KB.
      rewrite (MU15 (Z_to_bv 64 a)); [apply FK1; [exact Ha| exact KB]|].
      rewrite unsigned_lit by lia.
      destruct KB as [(b & INB & B1 & B2) | (a' & (cls' & FA' & fn' & INF & A1 & A2) & EA)].
      - pose proof (LK _ INB) as BB. pose proof (F3D _ INB) as BF. pose proof (FLD _ (or_intror INB)) as BL.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BB.
        cbn [app outside]. clear - B1 B2 BB BF BL NV ABKu SF3 LOA ALO LOW W0.
        repeat split; try exact I; lia.
      - subst a. pose proof (LK _ INF) as BB. pose proof (F3D _ INF) as BF.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BB, BF.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BB.
        cbn [app outside]. clear - A1 A2 BB BF NV ABKu FLBu F64 LOA ALO AHI LOW W0.
        rewrite !ShzArithA.shadow_of_div in *. unfold SHB in *. Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
    eapply vnv_tailA; try eassumption; try lia.
    -
      intros EMF y0' y1' y3' y4'. cbv beta.
      assert (EM : vnote_emA v (zlength l) = false) by exact EMF. rewrite EM. apply implAM_ret.
      eapply REL; [apply munch_refl| apply wmono_refl| exact MI4| rewrite EM; exact V4| exact SOF4| exact SSP4].
    -
      intros EMT m' y14' V' MUV WMV MIV SZV' GOT' SOC' SHO'. cbv beta.
      assert (EM : vnote_emA v (zlength l) = true) by exact EMT. rewrite EM.
      assert (HWV : Forall (fun iv => AddrAUS.img_hi <= fst iv) [(vA + 152, vA + 160)]) by (clear - VI; vnv_fall).
      pose proof (vnv_sof_hi _ m4 m' _ SOF4 MUV WMV HWV) as SOFV.
      pose proof (vnv_ssp_hi _ m4 m' _ SSP4 MUV WMV HWV) as SSPV.
      assert (ASV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv m').
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [| exact MUV| exact WMV| exact (vnv_ashsafe_hi _ HWV)].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact AS2| exact MU34| exact WM24| exact (vnv_ashsafe_hi _ HW34)]. }
      assert (WM1 : wmono psegsAUS m m1) by exact (ShadowKitA.wmono_grow psegsAUS _ _ GR1).
      assert (RCLV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rclean m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout).
      { eapply vnv_rclean; [| exact MUV| exact WMV| clear - VAB FV0 FV1; vnv_fallS].
        eapply vnv_rclean; [| exact MU14| exact WM14| clear - ABKu SF3 VAB FV0 FV1 LOA ALO LOW W0; vnv_fallS].
        eapply vnv_rclean; [exact RCL| exact MU1| exact WM1|]. unfold vnv_entW. clear - LOA ALO SLO FKRu SAF. vnv_fallS. }
      assert (STV : stk psegsAUS m' lo (SPF + -128)).
      { eapply vnv_stk_wmono; [exact ST1| | exact LOI]. intros x Hx. apply WMV. apply WM14. exact Hx. }
      assert (BYV : bytes_at psegsAUS m' (F3 + 32) (F_fmt_fp_lib.zb l)).
      { pose proof (vnv_c1_bytes m4 (F3 + 32) l LN4) as B4.
        eapply bytes_at_transport; [exact B4| exact MUV|]. unfold F_fmt_fp_lib.zb. rewrite length_map.
        cbn [disjoint_from]. split; [| exact I]. clear - VF3 RB. unfold zlength in RB. lia. }
      assert (SHFV : rw_cells psegsAUS m' (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20)).
      { eapply rw_cells_munch; [exact SHF4| exact MUV|]. intros x Hx. unfold vnv_shpat in Hx. cbn in Hx. cbn [outside].
        clear - Hx SF3 VAB FV0 FV1. split; [lia| exact I]. }
      assert (SZLV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m' (F3 + 32) (zlength l)).
      { apply shz0_shz; [lia| lia|].
        apply (shz0_sub psegsAUS m' (F3 + 32) 240); [lia| lia| lia| lia| lia|].
        eapply vnv_line_shz0; [lia| clear - F64; Z.div_mod_to_equations; lia| lia| exact SHFV]. }
      assert (AWV : Callee6a.asan_win m' (F3 + 32) (zlength l)).
      { destruct AWD as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
        split; [clear - AMR RB; unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
        split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia|].
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *. unfold shw in *.
        eapply wr_at_transport; [exact SW| intros x Hx; apply WMV; apply WM24; exact Hx]. }
      assert (RSTV : rng RNG lo (SPF + -128 - lo)) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
      assert (RLV : rng RNG (F3 + 32) (zlength l)) by (eapply ExecF.rng_sub; [exact RLN| lia| lia]).
      assert (WDV : CalleeF6a.win_shad_rng RNG (F3 + 32) (zlength l)).
      { clear - WD RB F64. unfold CalleeF6a.win_shad_rng in *. eapply ExecF.rng_sub; [exact WD| lia|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      eapply implAM_post_evt.
      { eapply (FWR (fun s so => psa_get_set so s) (fun s so so' => psa_set_set so' so s) RNG)
          with (bs := l) (p := F3 + 32) (lo := lo) (canary := canary); rewrite ?unsigned_lit by lia;
          try reflexivity; try eassumption.
        all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeFw6a.FW_STK; lia).
        all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia).
        all: try lia.
        }
      intros u st' ms' POST. destruct u.
      destruct POST as (k0 & k1 & k2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & k3 & k4 & k5 & k6 & m'' & EMS & MUF & WMF & MIF & STF & SOF5 & SSF).
      subst ms'. rewrite ?unsigned_lit in MUF by lia.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 A_VNV_REL)
          by (unfold A_VNV_REL; symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      eapply REL.
      + eapply vnv_munch_trans; [exact MUV| exact MUF|]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. tauto.
      + intros x Hx. apply WMF. apply WMV. exact Hx.
      + exact MIF.
      + rewrite EM. unfold VAT in *. eapply rw_cells_munch; [exact V'| exact MUF|]. intros x Hx. rewrite vcells_size in Hx.
        unfold VSIZE in Hx. cbn [outside]. clear - Hx VAB FV0 FV1 LOA ALO LOW W0. repeat split; try exact I; lia.
      + exact SOF5.
      + exact SSF.
  Qed.
End SpecA.
