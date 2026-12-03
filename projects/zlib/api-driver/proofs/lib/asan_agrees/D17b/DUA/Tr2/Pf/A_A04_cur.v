(* r0 (      ,                 ,           ; G2, the ASan ORIGINAL image; arm 4's own helper text, MINE). UNREAD.
   THE ORIGINAL's EDITION of the patched                (       ): [la_lbl_neq4], [slot_blk4A] and [cur_closeA] are
   the patched text's, byte for byte under the Orig module paths (they name no code point and no frame). [nf4_closeA]
   IS RESTATED over my Orig/DUA/Sp/A4_segA r1         's a4A_nf: the original's NF stores only the stream's three
   cursor fields (no stack slot is parked; s + 24 and its shadow address stay in a4 and s9), runs in target_run's own
   frame (sp = s1 = ac_s1 F) and ends at A4_R3 (the 16-bit read is inlined; the patched lemma ran to dsl_u16's call
   and carried dsl_step's frame cells). Its cursor-cell lines are the patched text's (l.334-354).
   The patched header follows. *)
(*         (ASan arm 4 [def_params],           ;          ): the stream's cursor stores inside an arm, closed (the ASan
   twin of U's          minvc_cur), so that A4A's glue stays small:
   - [slot_blk4A]: a K_DEF slot's stream lies 16 bytes into a payload block of the library arena (LibRepA.in_lib_arenaA),
     with the block's heap facts (AMalloc_iface.AI_block);
   - [cur_closeA]: stores into the stream's four cursor fields and into the free stack below some sp keep the opened
     invariant: the heap by AI_frame (the cursors in their block, the stack above ATOP + 4096), the representation by
     ZdRepLawsA.srep_defA_cur_frame and A_refileS's re-file at the same z / ds / n (REFILE);
   - [nf4_closeA]: A4_segA's NF segment (next_in = NULL, avail_in = 0, next_out = sc_out, three stack slots) up to the
     dsl_u16 call, closed by [cur_closeA].
   set 18 (                  , the C' port): NF parks two slots (S1 + 64 / 72); the auipc base is at S1 + 48 from
   a4A_l. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteA A_refileS A_refileA A_hclearA A_wisiteA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A04_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).

Lemma outside_ofF4c : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH x H2)].
Qed.

(** a field's shadow byte inside a block's whole granules: 0 (A8_axA's blk_shz_fieldA) *)
Lemma blk_shz_field4 : forall (m : mem) A k off,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_shadow m A k -> A mod 16 = 0 -> 0 <= A -> A + k <= 2^47 ->
  0 <= off -> 8 * (off / 8) + 8 <= k ->
  u8ro psegs m (Z.shiftr (A + off) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m A k off SH A16 A0 AK O0 OK.
  pose proof (SH (off / 8) ltac:(apply Z.div_pos; lia) ltac:(Z.div_mod_to_equations; lia)) as E.
  replace (8 * (off / 8) + 8 <=? k) with true in E by (symmetry; apply Z.leb_le; lia).
  assert (ES : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + off / 8 = Z.shiftr (A + off) 3 + SHB).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  rewrite ES in E.
  assert (R : 0 <= Z.shiftr (A + off) 3 + SHB < 2^47).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. Z.div_mod_to_equations. lia. }
  split; [lia|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi. assert (i = 0%nat) by lia. subst i. cbn [nth_error].
  unfold mrd. rewrite Z.add_0_r. rewrite E. reflexivity.
Qed.

Lemma set_nthN_nthN_id4c : forall {A} (l : list A) i (d0 : A), (N.to_nat i < length l)%nat -> set_nthN i l (nthN i l d0) = l.
Proof.
  intros A l i d0 H. rewrite set_nthN_set_nth, nthN_nth. revert l H. induction (N.to_nat i) as [|n IH]; intros [|a l] H;
    cbn in *; try lia; try reflexivity. f_equal. apply IH. lia.
Qed.

Lemma sd_h_d_h4c : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros []. reflexivity. Qed.

Section Cur4A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  (**        's re-file (A_refileA.refile_defA at the instance) *)
  Hypothesis REFILE : A_refileS.refile_defA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.

  (** a library-arena block and an LBL block are two blocks of the heap list *)
  Lemma la_lbl_neq4 : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b LA -> In b' LBL ->
    to_ablock b <> to_ablock b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (E1 : LBa F LA LBL = map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))
      by (unfold LBa; rewrite !map_app, <- !app_assoc; reflexivity).
    rewrite E1 in ND.
    exact (nodup_app_neq _ _ _ _ ND (in_map _ _ _ (in_or_app _ _ _ (or_intror Hb)))
             (in_or_app _ _ _ (or_introl (in_map _ _ _ Hb')))).
  Qed.

  (** a K_DEF slot's stream: 16 bytes into a payload block (p, A, k) of the library arena, with its heap facts *)
  Lemma slot_blk4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3)
      (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z),
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    exists HA (p : aptrA) A k, librepAx srep_defA srep_infA trepA tfpA m d (pws c) LA LBL HA
      /\ srep_defA m (bmapA (d_blocks d) LBL) HA pv z ds
      /\ In (p, A, k) LA /\ pv = A + 16 /\ 128 <= k
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A k
      /\ rngF RNG A k
      /\ rngF RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (k + 7))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_shadow m A k.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    destruct LR as [HA LX].
    pose proof LX as (_ & (_ & SLOTS) & _).
    pose proof (SLOTS (N.to_nat slot) ltac:(lia)) as SR0.
    rewrite <- !nthN_nth in SR0. rewrite NTH, PWSL in SR0.
    unfold slot_repA in SR0. cbn [h_p h_kind h_n] in SR0.
    destruct SR0 as (_ & _ & (blk & INB & EPV & BSZ) & SREP).
    destruct blk as [[p A] k]. unfold ab3_addr, ab3_size in EPV, BSZ. cbn [fst snd] in EPV, BSZ.
    assert (INL : In (p, A, k) LA) by exact (A_refileA.pay_arena_InA _ _ INB).
    assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact INL).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP IN)
      as (_ & ABR & R1 & R2 & SH & _).
    exists HA, p, A, k. split; [exact LX|]. split; [exact SREP|]. split; [exact INL|]. split; [exact EPV|].
    split; [lia|]. split; [exact ABR|]. split; [exact R1|]. split; [exact R2| exact SH].
  Qed.

  (** stores into the stream's cursor fields and into the free stack below [sp] keep the opened invariant *)
  Lemma cur_closeA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv sp : Z) (W : list (Z * Z)),
    actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    Forall (fun iv : Z * Z => fst iv < snd iv /\
              ((forall a, fst iv <= a < snd iv -> cur_ivlA pv a) \/ (ac_lo F <= fst iv /\ snd iv <= sp))) W ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) ->
    stk psegs m' (ac_lo F) sp ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m' c /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv slot z ds hn pv sp W AOK MO DI SLT NTH PWSL SPL SPH MU WM MI' FW CW STK'.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct (slot_blk4A F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL)
      as (HA & p & A & k & LX & SREP & INL & EPV & BSZ & ABR & R1 & R2 & SH).
    pose proof ABR as (BK & K0 & BT & A16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
    assert (CURB : forall a, cur_ivlA pv a -> pv <= a < pv + 36) by (intros a Ha; unfold cur_ivlA in Ha; lia).
    assert (INL' : In (p, A, k) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INL).
    (* ---- the heap (AI_frame),          's cells, the runtime cells ---- *)
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m').
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|SK]); cbn [fst snd] in *;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      - right; left. exists (to_ablock (p, A, k)). split; [apply In_LBa_l; exact INL'|].
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        cbn [fst snd]. pose proof (CURB l (CU l ltac:(lia))). pose proof (CURB (h - 1) (CU (h - 1) ltac:(lia))). lia.
      - left; left. lia. }
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d).
    { eapply A_wisiteA.aef_cells_munchW; [exact AEF| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|SK]); cbn [fst snd] in *.
      - pose proof (CURB l (CU l ltac:(lia))). lia.
      - lia. }
    assert (RT' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m').
    { eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|].
      intros x Hx. unfold A_hclearA.A_rt_pages in Hx. apply outside_ofF4c. eapply Forall_impl; [| exact FW].
      intros [l h] (LH & [CU|SK]) Hin; cbn [fst snd] in *.
      - pose proof (CURB x (CU x Hin)). lia.
      - lia. }
    (* ---- the shadow of a heap or stream address lies below both heap bands' reach ---- *)
    assert (SHR : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < HIGHMEM_LO).
    { intros a' Ha'. rewrite shadow_of_div. unfold SHB, HIGHMEM_LO. Z.div_mod_to_equations. lia. }
    (* ---- the call's frame rule: every other client address is untouched ---- *)
    assert (FRM : forall a, 0 <= a < 2^64 ->
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
               ~ A_refileS.strm_XA (bmapA (d_blocks d) LBL) pv ds a ->
               m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a R CL NX. split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
      apply outside_ofF4c. eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|SK]) Hin; cbn [fst snd] in *.
      - apply NX. left. unfold fp_strmA. pose proof (CURB a (CU a Hin)). lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake in CL.
        destruct CL as [CL|[CL|[CL|CL]]].
        + lia.
        + destruct CL as (iv & Hiv & R0).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X. lia.
        + destruct CL as (b & Hb & R0).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HP Hb) as X. lia.
        + destruct CL as (a' & Ha' & EA).
          assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [X|[(iv & Hiv & R0)|(cls & FA & fn & Hb & R0)]]; [lia| |].
            - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *. lia.
            - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as X.
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
                in X. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X. lia. }
          subst a. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in Hin.
          rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin. clear - Hin A' SK ALO AL.
          Z.div_mod_to_equations. lia. }
    (* ---- the representation at m' (the cursor law) ---- *)
    assert (SREP' : srep_defA m' (bmapA (d_blocks d) LBL) HA pv z ds).
    { eapply ZdRepLawsA.srep_defA_cur_frame; [exact SREP| | exact CW].
      intros a R P. split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
      apply outside_ofF4c. eapply Forall_impl; [| exact FW]. intros [l h] (LH & [CU|SK]) Hin; cbn [fst snd] in *.
      - pose proof (CURB a (CU a Hin)) as CA.
        destruct P as [[FS NC]|[FB|(a' & Ha' & EA)]].
        + exact (NC (CU a Hin)).
        + destruct FB as (b0 & bl0 & Hb0 & Hbl0 & R0).
          pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
          assert (NEb : to_ablock (p, A, k) <> to_ablock bl0) by exact (la_lbl_neq4 _ _ _ F LA LBL m _ _ HP INL INb).
          pose proof (blkA_disjoint AI _ _ _ F LA LBL m _ _ HP (In_LBa_l _ _ _ _ INL')
                        (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) NEb) as D.
          destruct bl0 as [[p1 A1] k1].
          cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
            in D.
          cbn [fst snd] in D. unfold ab3_addr, ab3_size in R0. cbn [fst snd] in R0. lia.
        + assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [FS|(b0 & bl0 & Hb0 & Hbl0 & R0)]; [unfold fp_strmA in FS; lia|].
            pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
            destruct (blkA_range AI _ _ _ F LA LBL m bl0 HP
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in X1. lia. }
          pose proof (SHR a' A') as SR. subst a. unfold HIGHMEM_LO, SHB in *. lia.
      - destruct P as [[FS _]|[FB|(a' & Ha' & EA)]].
        + unfold fp_strmA in FS. lia.
        + destruct FB as (b0 & bl0 & Hb0 & Hbl0 & R0).
          pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
          destruct (blkA_range AI _ _ _ F LA LBL m bl0 HP
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3). lia.
        + assert (A' : 0 <= a' < 2^47).
          { destruct Ha' as [FS|(b0 & bl0 & Hb0 & Hbl0 & R0)]; [unfold fp_strmA in FS; lia|].
            pose proof (LibRepAP.bmapA_In _ _ _ _ Hbl0) as INb.
            destruct (blkA_range AI _ _ _ F LA LBL m bl0 HP
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INb))))) as (X1 & X2 & X3).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in X1. lia. }
          pose proof (SHR a' A') as SR. subst a. unfold HIGHMEM_LO, SHB in *. lia. }
    (* ---- the re-file at the same stream, state and n ---- *)
    destruct (REFILE F RNG d s m m' c LA LBL errv HA slot z z ds ds hn hn pv sp AOK MO LX DI SLT NTH PWSL SPL SPH
                FRM HP' AEF' MI' RT' STK' SREP' eq_refl (or_introl eq_refl) (fun X => X))
      as (MOr & PR & _ & _).
    assert (ED : A_refileS.refile_dA d slot z ds hn = d).
    { unfold A_refileS.refile_dA. rewrite <- NTH. rewrite set_nthN_nthN_id4c; [apply sd_h_d_h4c|].
      pose proof LX as (_ & _ & _ & _ & _ & _ & HL & _). lia. }
    rewrite ED in MOr.
    split; [| exact PR].
    apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m' c)). exists LA, LBL, errv. exact MOr.
  Qed.


  (** THE ORIGINAL's NF (my A_A04_walk.a4A_nf: next_in = NULL, avail_in = 0, next_out = sc_out, each behind its shadow
      check; NO stack slot is parked: s + 24 stays in a4 and its shadow address in a5 (r2; 11-15: s9); the r2 register
      file: s6 = SHB, s7 = SB, s10 = V (11-15: s8 = SHB, s11 = V)), the invariant closed by
      [cur_closeA] at sp = ac_sp F. The patched nf4_closeA parked two slots of dsl_step's frame and ran to dsl_u16's
      call; the original's 16-bit read is inlined (a4A_r3 / a4A_r4), so this lemma ends at A4_R3. FB (the fake
      frame's base) is read by s7 only *)
  Lemma nf4_closeA : forall (F : actxA) (FR : bvmap 5 word) (fc : bv 32) (FB : Z) (RNG : footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (slot : N) (z : zstrm) (ds : deflate_state)
      (hn pv DO : Z) (Q : machine_state -> Prop)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> 0 <= DO < 2^64 ->
    (forall m' : mem, MemInvAc LIB hp AI glob_shzA F RNG d s m' c ->
       munch [(pv, pv + 12); (pv + 24, pv + 32)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> presFA AI F (winVA F) m m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz DO)] ->
       forall y10 y13 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) y10 x11 (wz DO) y13 (wz (pv + 24))
                  (wz (Z.shiftr (pv + 24) 3 + SHB)) x16 x17
                  (wz pv) x19 x20 x21 (wz SHB) (wz (Z.shiftr FB 3 + SHB)) x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz A_A04_walk.A4_R3) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 (wz DO) x13 x14 x15 x16 x17
               (wz pv) x19 x20 x21 (wz SHB) (wz (Z.shiftr FB 3 + SHB)) x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A_A04_walk.A4_NF) fc None m (seg_rom psegs)).
  Proof.
    intros F FR fc FB RNG d s m c LA LBL errv slot z ds hn pv DO Q y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x19
           x20 x21 x24 x25 x27 x28 x29 x30 x31 AOK ESP MO DI SLT NTH PWSL DOR K.
    unfold A_TRF_SIZE in ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & _).
    destruct (slot_blk4A F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL)
      as (HA & p & A & k & LX & SREP & INL & EPV & BSZ & ABR & R1 & R2 & SH).
    pose proof ABR as (BK & K0 & BT & A16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
    unfold ARM_STACK_A in ALS.
    (* the patched text's l.334-354 follow, byte for byte *)
    (* ---- the cursor cells, their shadow bytes, the footprint ---- *)
    destruct (ZdRepLawsA.srep_defA_cur _ _ _ _ _ _ SREP) as (ni & ai & no & ao & CN & CA & CO & CAO).
    rewrite Z.add_0_r in CN.
    assert (C0 : rw_cells psegs m pv [C8 ni; C4 ai]).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m pv [C8 ni] [C4 ai])).
      split; [exact CN| exact CA]. }
    assert (SH0 : u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0]).
    { rewrite EPV. exact (blk_shz_field4 m A k 16 SH A16 ltac:(lia) ltac:(lia) ltac:(lia)
                            ltac:(Z.div_mod_to_equations; lia)). }
    assert (SH8 : u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0]).
    { rewrite EPV. replace (A + 16 + 8) with (A + 24) by lia.
      exact (blk_shz_field4 m A k 24 SH A16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)). }
    assert (SH24 : u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0]).
    { rewrite EPV. replace (A + 16 + 24) with (A + 40) by lia.
      exact (blk_shz_field4 m A k 40 SH A16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)). }
    assert (RP : rngF RNG pv 40) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R1| lia| lia]).
    assert (RPS : rngF RNG (Z.shiftr pv 3 + SHB) 14).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R2| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - EPV BSZ A16 K0 BK; Z.div_mod_to_equations; lia. }
    (* ==== NF (the original's segment) ==== *)
    eapply (A_A04_walk.a4A_nf FR fc (ac_s1 F) (V_A F) FB Q RNG m pv DO ni ai no);
      [ | lia | lia | exact DOR | exact MI | exact C0 | exact CO | exact SH0 | exact SH8 | exact SH24
      | exact RP | exact RPS | ].
    { unfold ASegKitA.zsblkS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      clear - EPV BSZ BK BT AL AH ALO ALS AAB AB47 ESP. Z.div_mod_to_equations. lia. }
    intros m' MU WM MI' C0' C24' y10 y13.
    set (W := [(pv, pv + 12); (pv + 24, pv + 32)]) in MU.
    assert (FW : Forall (fun iv : Z * Z => fst iv < snd iv /\
                           ((forall a, fst iv <= a < snd iv -> cur_ivlA pv a)
                            \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F))) W).
    { subst W.
      constructor; [cbn [fst snd]; split; [lia| left; intros a Ha; unfold cur_ivlA; lia]|].
      constructor; [cbn [fst snd]; split; [lia| left; intros a Ha; unfold cur_ivlA; lia]|].
      constructor. }
    assert (CW : exists ni ai no ao : word, zs_curwA m' pv ni ai no ao).
    { exists (wz 0), (wz 0), (wz DO), ao. unfold zs_curwA.
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' pv [C8 (wz 0)] [C4 (wz 0)])
                    C0') as [X1 X2].
      rewrite Z.add_0_r. split; [exact X1|]. split; [exact X2|]. split; [exact C24'|].
      eapply rw_cells_transport; [exact CAO| exact MU| exact WM|]. subst W. cbn [disjoint_from cells_size csize].
      repeat split; try exact I; lia. }
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. subst W. cbn [disjoint_from].
      repeat split; try exact I; lia. }
    destruct (cur_closeA F RNG d s m m' c LA LBL errv slot z ds hn pv (ac_sp F) W AOK MO DI SLT NTH PWSL
                ltac:(lia) ltac:(lia) MU WM MI' FW CW STK') as (MC' & PR).
    exact (K m' MC' MU WM MI' PR C0' C24' y10 y13).
  Qed.
End Cur4A.
