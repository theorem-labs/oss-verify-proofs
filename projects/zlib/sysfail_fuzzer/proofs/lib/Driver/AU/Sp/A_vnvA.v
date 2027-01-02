(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanSetShF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
 From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import NoteKitA.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Definition A_DSL_VNOTE_V : Z := AddrAUS.f_dsl_vnote_v.

Definition A_VNV_REL : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_vnote_v + 0x270)).

Definition vnv_shpat : list cell := map (fun x => C1 (Z_to_bv 8 x)) (repeat (-15) 4 ++ repeat 0 30 ++ repeat (-13) 10).

Definition vnv_saves (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word) : list cell :=
  [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Ltac vnv_hide_cells_but H0 :=
  repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => tryif constr_eq H H0 then fail else (let T := type of H in change (id T) in H)
  end.
Ltac vnv_unhide_cells MU :=
  repeat match goal with
  | H : id (rw_cells _ _ _ _) |- _ =>
      unfold id in H; eapply rw_cells_munch in H;
      [| exact MU
       | intros x Hx; cbn in Hx; cbn [outside]; split; [lia| exact I]]
  end.

Definition A_VNV_SMRET : Z :=(addr! (AddrAUS.f_dsl_vnote_v + 0x78)).

Definition vnv_entW (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (lo SPF : Z) : list (Z * Z) :=
  [(lo, SPF); (shadow_of lo, shadow_of SPF);
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ);
   (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L),
    shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8)].

Lemma vnv_entW_out : forall L lo SPF x, 0 <= lo -> lo + 4096 + 128 <= SPF -> SPF <= 2^47 ->
  outside (vnv_entW L lo SPF) x ->
  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
       stk_out (SPF + -128) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) x
  /\ outside [(SPF + -128, SPF)] x.
Proof.
  intros L lo SPF x L0 LS SH O. unfold vnv_entW in O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & _).
  split; [| cbn [outside]; split; [lia| exact I]].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK.
  assert (S1 : shadow_of lo <= shadow_of (SPF + -128 - 4096)) by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  assert (S2 : shadow_of (SPF + -128 - 4096) + Z.of_nat (nshz (SPF + -128 - 4096) 4096) <= shadow_of SPF).
  { rewrite ShzArithA.nshz_val by lia. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  intros [H|[H|[H|[H|[]]]]]; cbn [fst snd] in H; lia.
Qed.

Section ShzBack.
  Context {rc : runConstT}.

  Lemma vnv_shz0_back : forall L (m m0 m' : word -> option byte) lo SPF W,
    ATOP <= lo -> lo + W <= SPF -> 16384 <= W -> W mod 32 = 0 -> SPF mod 32 = 0 -> SPF <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    stk_shz0 psegsAUS m SPF W -> munch [(SPF + -128, SPF)] m m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
       stk_out (SPF + -128) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) m0 m' ->
    stk_shz0 psegsAUS m' (SPF + -128) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
    stk_shz0 psegsAUS m' SPF W.
  Proof.
    intros L m m0 m' lo SPF W LOA LOW W0 W32 SP32 SPH FKR SZ MU AGO SZ'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FKR.

    assert (PIECE : forall P len, SPF - W <= P -> P + len <= SPF -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
                      (P + len <= SPF + -128 - 4096 \/ SPF + -128 <= P) ->
                      shz0 psegsAUS m P len -> shz0 psegsAUS m' P len).
    { intros P len P1 P2 P8 L8 L0 PS H. unfold shz0, u8ro in *.
      eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
      - intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (clear; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros i Hi. rewrite repeat_length in Hi.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (clear; lia).
        change (2 ^ 3) with 8 in *.
        intros [H1|[H1|[H1|[H1|[]]]]]; cbn [fst snd] in H1; Z.div_mod_to_equations; lia. }
    assert (A1 : shz0 psegsAUS m' (SPF - W) (W - 4224)).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegsAUS m (SPF - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    assert (A3 : shz0 psegsAUS m' (SPF + -128) 128).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegsAUS m (SPF - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    replace (SPF + -128 - 4096) with (SPF - W + (W - 4224)) in SZ' by lia.
    pose proof (shz0_app psegsAUS m' (SPF - W) (W - 4224) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A1 SZ') as A12.
    replace (SPF + -128) with (SPF - W + (W - 4224 + 4096)) in A3 by lia.
    pose proof (shz0_app psegsAUS m' (SPF - W) (W - 4224 + 4096) 128 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A12 A3) as A123.
    replace (W - 4224 + 4096 + 128) with W in A123 by lia. exact A123.
  Qed.
End ShzBack.

Lemma vnv_forall_skipn_hd : forall (P : Z -> Prop) (l : list Z) n b rest, Forall P l -> skipn n l = b :: rest ->
  P b /\ Forall P rest.
Proof.
  intros P l. induction l as [|x l IH]; intros n b rest H E.
  - destruct n; cbn in E; discriminate.
  - destruct n as [|n]; cbn in E.
    + injection E as <- <-. inversion H; subst. split; assumption.
    + inversion H; subst. eapply IH; [eassumption| exact E].
Qed.

Definition A_VNV_CNT : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_vnote_v + 0x1bc)).
Definition A_VNV_TERSE : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_vnote_v + 0x1f8)).

Section CntA.
  Context {rc : runConstT}.

  Lemma vnv_cells_c1 : forall (m : word -> option byte) A n (bs : list Z),
    rw_cells psegsAUS m A [CB n (F_fmt_fp_lib.zb bs)] -> rw_cells psegsAUS m A (map (fun c => C1 (Z_to_bv 8 c)) bs).
  Proof.
    intros m A n bs H.
    assert (EB : cells_bytes (map (fun c => C1 (Z_to_bv 8 c)) bs) = F_fmt_fp_lib.zb bs).
    { clear H. induction bs as [|c bs IH]; [reflexivity|]. cbn [map cells_bytes cbytes app]. unfold F_fmt_fp_lib.zb in *.
      cbn [map]. f_equal. exact IH. }
    assert (ES : cells_size (map (fun c => C1 (Z_to_bv 8 c)) bs) = length bs).
    { clear H EB. induction bs as [|c bs IH]; [reflexivity|]. cbn [map cells_size csize length]. f_equal. exact IH. }
    assert (EW : cells_wf (map (fun c => C1 (Z_to_bv 8 c)) bs)).
    { clear H EB ES. induction bs as [|c bs IH]; [exact I|]. split; [exact I| exact IH]. }
    destruct H as ((WF & BA) & WR). cbn [cells_wf cell_wf] in WF. destruct WF as [WL _].
    split; [split|].
    - exact EW.
    - rewrite EB. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA. exact BA.
    - rewrite ES. cbn [cells_size csize] in WR. unfold F_fmt_fp_lib.zb in WL. rewrite length_map in WL. subst n.
      rewrite Nat.add_0_r in WR. exact WR.
  Qed.
End CntA.

Definition A_VNV_TAILW : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_vnote_v + 0x26c)).

Definition A_VNV_SNPRET : Z := (addr! (AddrAUS.f_dsl_vnote_v + 0x1a8)).

Definition vnv_W (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (lo SPF vA : Z) : list (Z * Z) :=
  vnv_entW L lo SPF ++ [(vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)].

Definition vnote_vmcA (fold : Z) (v : vmc) (l : list Z) (emitted : bool) : vmc :=
  set_out v (mv_out_bytes v + zlength l) (if emitted then mv_out_written v + zlength l else mv_out_written v)
          (if fold =? 0 then mv_digest v else DslBytes.fnv_fold (mv_digest v) l).
Definition vnote_emA (v : vmc) (n : Z) : bool := (mv_terse v =? 0) && (mv_out_written v + n <=? 262144).

Lemma vnv_line_shz0 : forall `{rc : runConstT} (m : word -> option byte) F3, 0 <= F3 -> F3 mod 8 = 0 -> F3 + 512 <= 2^47 ->
  rw_cells psegsAUS m (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20) -> shz0 psegsAUS m (F3 + 32) 240.
Proof.
  intros rc m F3 F0 F8 FB H. unfold shz0.
  assert (N : nshz (F3 + 32) 240 = 30%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((F3 + 32 + 240 - 1) / 8 - (F3 + 32) / 8 + 1) with 30 by (Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N. replace (shadow_of (F3 + 32)) with (shadow_of F3 + 4)
    by (rewrite !ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia).
  unfold vnv_shpat in H. cbn [map repeat app] in H.
  change (rw_cells psegsAUS m (shadow_of F3)
            ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))]
             ++ (repeat (C1 (Z_to_bv 8 0)) 30
                 ++ (repeat (C1 (Z_to_bv 8 (-13))) 10 ++ repeat (C1 (Z_to_bv 8 0)) 20)))) in H.
  apply rw_cells_app in H. destruct H as [_ H]. apply rw_cells_app in H. destruct H as [H _].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ H) as B.
  cbn [repeat cells_bytes cbytes app] in B. unfold u8ro. exact B.
Qed.

Definition vnv_roapart (W : list (Z * Z)) : Prop :=
  Forall (fun iv => AddrAUS.sec_text_lo <= fst iv /\ (snd iv <= shadow_of AddrAUS.img_lo \/ shadow_of ((AddrAUS.sec_text_lo + 1023) / 1024 * 1024) <= fst iv)) W.

Lemma vnv_dj_ro : forall W A n, vnv_roapart W -> A + n <= AddrAUS.sec_text_lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n HW HA; cbn [disjoint_from]; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn [fst snd] in F1. split; [lia| exact (IH A n F2 HA)].
Qed.
Lemma vnv_dj_rosh : forall W A n, vnv_roapart W -> shadow_of AddrAUS.img_lo <= A -> A + n <= shadow_of ((AddrAUS.sec_text_lo + 1023) / 1024 * 1024) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n HW H0 HA; cbn [disjoint_from]; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn [fst snd] in F1. split; [lia| exact (IH A n F2 H0 HA)].
Qed.

Section RoKit.
  Context {rc : runConstT}.

  Lemma vnv_astr_munch : forall RNG m m' W a s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok RNG m a s -> munch W m m' -> wmono psegsAUS m m' ->
    vnv_roapart W -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok RNG m' a s.
  Proof.
    intros RNG m m' W a s (B & FA & A0 & AH & U & (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) & WS) MU WM HW.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI in AH.
    split; [| split; [exact FA| split; [exact A0| split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI; exact AH|
             split; [| split; [| exact WS]]]]]].
    - change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in *. eapply bytes_at_transport; [exact B| exact MU|].
      apply vnv_dj_ro; [exact HW|].
      unfold F_fmt_fp_lib.zb. rewrite length_app, length_map. cbn [length]. unfold zlength in AH. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
      apply vnv_dj_rosh; [exact HW| |]; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, zlength in *; Z.div_mod_to_equations; lia.
    - split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI. repeat (split; [assumption|]).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *. unfold shw in *.
      eapply wr_at_transport; [exact SW| exact WM].
  Qed.

  Lemma vnv_aargs_munch : forall RNG m m' W slots args,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aargs_ok RNG m slots args -> munch W m m' -> wmono psegsAUS m m' ->
    vnv_roapart W -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aargs_ok RNG m' slots args.
  Proof.
    intros RNG m m' W slots args. revert slots.
    induction args as [|a args IH]; intros slots H MU WM HW; [destruct slots; exact I|].
    destruct slots as [|w slots];
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aargs_ok] in H |- *; [destruct H|].
    destruct H as (HA & HR). split; [| exact (IH slots HR MU WM HW)].
    destruct a; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.aarg_ok] in *; try exact HA.
    eapply vnv_astr_munch; eassumption.
  Qed.
End RoKit.

Lemma vnv_munch_trans : forall (W W1 W2 : list (Z * Z)) (m m1 m2 : word -> option byte),
  munch W1 m m1 -> munch W2 m1 m2 -> (forall x, outside W x -> outside W1 x /\ outside W2 x) -> munch W m m2.
Proof. intros W W1 W2 m m1 m2 M1 M2 H x Hx. destruct (H _ Hx) as [O1 O2]. rewrite (M2 x O2). apply M1. exact O1. Qed.

Lemma vnv_roapart_entW : forall `{rc : runConstT} L lo SPF F3,
  ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F3 (F3 + 512) ->
  vnv_roapart (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)]).
Proof.
  intros rc L lo SPF F3 LOA LS SH AF FK F3K. pose proof (@ATOP_lo rc) as AL.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_roapart, vnv_entW. cbn [app].
  repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
  all: unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma vnv_dj_entW_above : forall `{rc : runConstT} L lo SPF F3 A n,
  ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 -> SPF <= A -> 0 <= n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F3 (F3 + 512) ->
  disjoint_from (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)]) A n.
Proof.
  intros rc L lo SPF F3 A n LOA LS SH SA N0 FK F3K. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_entW. cbn [app disjoint_from].
  repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma vnv_dj_entW_img : forall `{rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} L lo SPF F3 A n,

  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 -> 0 <= A -> A + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi -> 0 <= n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F3 (F3 + 512) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from (vnv_entW L lo SPF ++ [(F3, F3 + 24); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F3 + 44)]) A n.
Proof.
  intros rc L lo SPF F3 A n LOA LS SH A0 AN N0 FK F3K. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_entW. cbn [app disjoint_from].
  repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma vnv_fk_V : forall `{rc : runConstT} LB (m m' : word -> option byte) vA v cls FA fn,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
  In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) LB ->
  FA <= vA -> vA + 648 <= FA + fn -> 0 <= vA -> vA + 648 <= 2^47 ->
  VAT psegsAUS m vA v -> VAT psegsAUS m' vA v.
Proof.
  intros rc LB m m' vA v cls FA fn FK IN F0 F1 V0 V1 V. unfold VAT in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_agreeA; [exact V|]. intros a Ha. rewrite vcells_size in Ha. unfold VSIZE in Ha.
  apply FK; [lia|]. left. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn).
  split; [exact IN|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
  lia.
Qed.

Lemma vnv_fk_Vsh : forall `{rc : runConstT} LB (m m' : word -> option byte) vA cls FA fn,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
  In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cls) FA fn) LB ->
  FA <= vA -> vA + 648 <= FA + fn -> 0 <= vA -> vA mod 8 = 0 -> vA + 648 <= 2^47 ->
  u8ro psegsAUS m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81) -> u8ro psegsAUS m' (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81).
Proof.
  intros rc LB m m' vA cls FA fn FK IN F0 F1 V0 V8 V1 U. unfold u8ro in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bytes_at_agreeL; [exact U|]. intros x Hx. rewrite repeat_length in Hx.
  change (Z.of_nat 81) with 81 in Hx.
  apply FK; [unfold SHB in *; rewrite Z.shiftr_div_pow2 in Hx by lia; change (2 ^ 3) with 8 in Hx; Z.div_mod_to_equations; lia|].
  right. exists (8 * (x - SHB)). split.
  - exists cls, FA, fn. split; [exact IN|].
    unfold SHB in *. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx. Z.div_mod_to_equations. lia.
  - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace (8 * (x - 2147450880)) with ((x - 2147450880) * 8) by lia. rewrite Z.div_mul by lia. lia.
Qed.

Lemma vnv_dj_entW_sho : forall `{rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} L lo SPF F3 A n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 -> A = shadow_of AddrAUS.d_stdout -> n = 1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F3 (F3 + 512) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from (vnv_entW L lo SPF ++ [(F3, F3 + 24); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of F3 + 44)]) A n.
Proof.
  intros rc L lo SPF F3 A n LOA LS SH A0 N0 FK F3K. subst A n. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_entW. cbn [app disjoint_from].
  repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma vnv_cells_mid : forall `{rc : runConstT} (m : word -> option byte) A pre c post,
  rw_cells psegsAUS m A (pre ++ c :: post) -> rw_cells psegsAUS m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros rc m A pre c post H. apply rw_cells_app in H. destruct H as [_ H].
  change (c :: post) with ([c] ++ post) in H. apply rw_cells_app in H. exact (proj1 H).
Qed.

Lemma vnv_stk_wmono : forall `{rc : runConstT} (m m' : word -> option byte) lo hi,
  stk psegsAUS m lo hi -> wmono psegsAUS m m' -> AddrAUS.img_hi <= lo -> stk psegsAUS m' lo hi.
Proof.
  intros rc m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
  split; [exact WV'|].
  rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
  rewrite ref_wview_overlay in WV' by (rewrite Mem.wa_unsigned by lia; lia).
  destruct (m' (Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
Qed.

Lemma vnv_c1_bytes : forall `{rc : runConstT} (m : word -> option byte) A (bs : list Z),
  rw_cells psegsAUS m A (map (fun c => C1 (Z_to_bv 8 c)) bs) -> bytes_at psegsAUS m A (F_fmt_fp_lib.zb bs).
Proof.
  intros rc m A bs H.
  assert (EB : cells_bytes (map (fun c => C1 (Z_to_bv 8 c)) bs) = F_fmt_fp_lib.zb bs).
  { clear H. induction bs as [|c bs IH]; [reflexivity|]. cbn [map cells_bytes cbytes app]. unfold F_fmt_fp_lib.zb in *.
    cbn [map]. f_equal. exact IH. }
  destruct H as ((_ & BA) & _). rewrite EB in BA. exact BA.
Qed.

Lemma vnv_outside_app : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[a b] W1 IH]; cbn [app outside]; intros W2 x H; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH _ _ H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.

Lemma vnv_munch3 : forall (W1 W2 W3 : list (Z * Z)) (m1 m2 m3 m4 : word -> option byte),
  munch W1 m1 m2 -> munch W2 m2 m3 -> munch W3 m3 m4 -> munch (W1 ++ W2 ++ W3) m1 m4.
Proof.
  intros W1 W2 W3 m1 m2 m3 m4 M1 M2 M3 x Hx. destruct (vnv_outside_app _ _ _ Hx) as [O1 O23].
  destruct (vnv_outside_app _ _ _ O23) as [O2 O3]. rewrite (M3 x O3), (M2 x O2). apply M1. exact O1.
Qed.

Lemma vnv_dj_hi : forall (W : list (Z * Z)) A n,
  Forall (fun iv => AddrAUS.img_hi <= fst iv) W -> A + n <= AddrAUS.img_hi -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W A n.
Proof.
  intros W A n HW HA. induction HW as [|[a b] W Hab HW IH]; cbn [disjoint_from]; [exact I|].
  cbn [fst] in Hab. split; [lia| exact IH].
Qed.

Lemma vnv_sof_hi : forall `{rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} W (m m' : word -> option byte) so,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.stdout_file m so -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
  Forall (fun iv => AddrAUS.img_hi <= fst iv) W -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.stdout_file m' so.
Proof.
  intros rc W m m' so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM HW.
  assert (D1 : disjoint_from W RSTDOUT 232) by (apply vnv_dj_hi; [exact HW| lia]).
  assert (D2 : disjoint_from W RSTDOUT_BUF 1024) by (apply vnv_dj_hi; [exact HW| lia]).
  exists flags, mode, tail, bufbytes.
  split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| exact D1]|].
  split; [exact F2|].
  split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| exact D2]|].
  exact (conj F4 (conj F5 F6)).
Qed.

Lemma vnv_ssp_hi : forall `{rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} W (m m' : word -> option byte) c,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
  Forall (fun iv => AddrAUS.img_hi <= fst iv) W -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m' c.
Proof.
  intros rc W m m' c [G1 G2] MU WM HW.
  assert (D1 : disjoint_from W OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp 8)
    by (apply vnv_dj_hi; [exact HW| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp; lia]).
  assert (D2 : disjoint_from W OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard 8)
    by (apply vnv_dj_hi; [exact HW| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard; lia]).
  split; [eapply rw_cells_transport; [exact G1| exact MU| exact WM| exact D1]|
          eapply rw_cells_transport; [exact G2| exact MU| exact WM| exact D2]].
Qed.

Lemma vnv_ashsafe_hi : forall W, Forall (fun iv => AddrAUS.img_hi <= fst iv) W ->OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe W.
Proof.
  intros W HW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe.
  repeat split; apply vnv_dj_hi; first [exact HW | lia].
Qed.

Lemma vnv_rclean : forall `{rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} W (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
  Forall (fun iv => snd iv <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) \/ shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) <= fst iv) W ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rclean m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout.
Proof.
  intros rc W m m' [SH LT] MU WM HW. split; [| exact LT].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi].
  lazymatch goal with |- disjoint_from _ ?a ?n =>
    assert (E : a = shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) /\ n = shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) - shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) by (split; reflexivity); destruct E as [E1 E2]; rewrite E2, E1 end.
  clear - HW. induction HW as [|[a b] W Hab HW IH]; cbn [disjoint_from]; [exact I|]. cbn [fst snd] in Hab.
  split; [lia| exact IH].
Qed.

Ltac vnv_fall := cbn [app]; repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
  rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div AddrAUS.img_lo), ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div ((AddrAUS.sec_text_lo + 1023) / 1024 * 1024)), ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)),
    ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout));
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB; lia.

Section SpecA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Definition vnv_postA (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint)
      (st0 : PStateA) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (lo SPF W vA fold : Z) (v : vmc)
      (l : list Z) (canary : word) (m : word -> option byte)
      (x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : unit -> PStateA -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                            (m' : word -> option byte),
      ms' = MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (ret_pc x1) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc'
      /\ munch (vnv_W L lo SPF vA) m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
      /\ stk psegsAUS m' lo SPF /\ stk_shz0 psegsAUS m' SPF W
      /\ VAT psegsAUS m' vA (vnote_vmcA fold v l (vnote_emA v (zlength l)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.stdout_file m' (psa_so st')
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m' canary
      /\ AHEAPa L RNG (psa_m st0) LB m'
      /\ (forall a, 0 <= a < 2^64 -> ~ (vA + 144 <= a < vA + 168) ->
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB a
             \/ exists a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB a' /\ a = shadow_of a') ->
            m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
End SpecA.
