(*                      (             ;    ,     ; DRAFT): THE HEAD of AU arm 1 (OP_COMPRESS, dsl.c, inlined in target_run of the
   r2 ASAN+UBSAN pin), symbol plus offset. From the op-table target +0x1378 (A_ARM_ENTRY 1) through stage_bytes, compressBound,
   the first dsl_flag, the destLen cap (min(bound, 0x4000), or dsl_bounded(SC_OUT) = two dsl_u8 and the mod 16385), the store
   *destLen := cap, dsl_choice(11) and the second dsl_flag, to compress / compress2's call point +0x2bac (AU1_RET_F2), where
            's CALL piece (Sp/A1_callA) and then          's TAIL (Pf/AU_A01_tail.tail01) take over.
   The frame facts the call point hands on (frame01): the slots, the scratch runs (Pf/AU_A02_proof.scrkA), destLen's word and
   the rest of the locals band, destLen's shadow byte (unpoisoned by +0x1378) and the rest of the band's shadow; carried across
   the calls by presFA over winVA (Sp/ArmTopKitA's client lemmas) and across the head's two stores by their write sets. The
   template is          's Pf/AU_A02_proof.v (arm 2's head); its carry-kit lemmas are used by name. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone AFake_iface ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2 compressBound_seg_r2 compressBound_seg_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a ImplAKit ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA ASpPres A8_lemA A8_axA A1_axA A1_fkwA ArmTopKitA AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA A_zallocA A_hsiteS ArmKitM1A ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A01_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_proof AU_A26_stage AU_A01_bnd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation SHO a := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
#[local] Abbreviation CB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB.
#[local] Abbreviation C8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.
#[local] Abbreviation C1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1.
#[local] Abbreviation cells_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size.
#[local] Abbreviation fkband := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells.
#[local] Abbreviation geoA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.geoA.
#[local] Abbreviation scrkA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA.

(**     copy (Pf/AU_A26_proof.v l.79; 11-15 Both DUA/Sp/A26A.v l.80): sc_in's payload is a scratch interval *)
Lemma scr_in01 : forall (LA LA0 : list ablk3) p1 p2 p3 p4 A1 A2 A3 A4,
  LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.scr_ivsA LA [(A1 + 16, A1 + 16 + 8192)].
Proof.
  intros LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ->. intros iv [<-|[]].
  exists (p1, A1, 8208). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [| lia].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.scr_tailA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia.
  cbn. right; right; left; reflexivity.
Qed.

(** the locals band split at destLen's word (F + 32) *)
Lemma band_split01 : forall (m : mem) A j, rw_cells psegs m A [CB 448 j] ->
  exists w j40, rw_cells psegs m A [C8 w] /\ rw_cells psegs m (A + 8) [CB 440 j40].
Proof.
  intros m A j H.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m A [] 448 j [] [8; 440]%nat) in H; [| reflexivity].
  cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_consA in H as [H0 H1].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.rw_cells_cb_wordsA m _ [] 1 _ [] H0) as H0'.
  cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zcells] in H0'.
  do 2 eexists. split.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_eqaddrA; [exact H0'| lia].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_eqaddrA;
      [exact H1| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia].
Qed.

(** the band's shadow cut after its first byte (destLen's) *)
Lemma fkband_split01 : forall (m : mem) A, rw_cells psegs m A fkband ->
  (exists b, rw_cells psegs m A [C1 b]) /\ rw_cells psegs m (A + 1) (skipn 1 fkband).
Proof.
  intros m A H.
  assert (E : fkband = firstn 1 fkband ++ skipn 1 fkband) by (symmetry; apply firstn_skipn).
  rewrite E in H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H0 H1].
  assert (S0 : cells_size (firstn 1 fkband) = 1%nat) by reflexivity.
  rewrite S0 in H1. split; [| exact H1].
  exists (Z_to_bv 8 (nth 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh 0)). exact H0.
Qed.

(**          's geometry tactics (    copy, Pf/AU_A02_proof.v l.396-412; Ltac does not leave its Section) *)
Ltac geo_open01 G :=
  let fs := fresh "fs" in let GFR := fresh "GFR" in let GFS := fresh "GFS" in let GFV := fresh "GFV" in
  let GDJ := fresh "GDJ" in let GA1 := fresh "GA1" in let G47 := fresh "G47" in let GSP := fresh "GSP" in
  let GAL := fresh "GAL" in let GAH := fresh "GAH" in let G32 := fresh "G32" in let GF32 := fresh "GF32" in
  let GS1 := fresh "GS1" in let L1 := fresh "L1" in let L2 := fresh "L2" in
  destruct G as (fs & GFR & GFS & GFV & GDJ & GA1 & G47 & GSP & GAL & GAH & G32 & GF32 & GS1);
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ GFR) as L1;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ GA1) as L2;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in GFR, GA1, L1, L2;
  unfold A_V_OFF, A_V_SIZE in GFV.

Ltac dj01 := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize length fst snd];
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div;
  unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *;
  Z.div_mod_to_equations; lia.

(** the frame facts at the call point: slots, scratch runs, destLen's word w and the rest of the locals band, destLen's
    shadow byte (0, unpoisoned) and the rest of the band's shadow *)
Definition frame01 (F : actxA) (w : word) (j40 : list byte) (m : mem) : Prop :=
  pslotsA F m /\ scrkA F m
  /\ rw_cells psegs m (ac_fr F + 32) [C8 w] /\ rw_cells psegs m (ac_fr F + 40) [CB 440 j40]
  /\ rw_cells psegs m (SHO (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] /\ rw_cells psegs m (SHO (ac_fr F) + 5) (skipn 1 fkband).

Section Frame01.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** (1) +0x1378: destLen's shadow byte := 0 *)
  Lemma frame01_entry : forall F A1 (m m1 : mem),
    geoA F A1 -> pslotsA F m -> pscratchA F m ->
    munch [(SHO (ac_fr F) + 4, SHO (ac_fr F) + 5)] m m1 -> wmono psegs m m1 ->
    rw_cells psegs m1 (SHO (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    exists w j40, frame01 F w j40 m1.
  Proof.
    intros F A1 m m1 G PS PSC MU WM Z4.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA_of_pscratchA F m PSC) as SK.
    pose proof PSC as (_ & _ & _ & _ & (jb & BAND) & FKB & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in BAND.
    destruct (band_split01 m _ jb BAND) as (w & j40 & BW & BR).
    destruct (fkband_split01 m _ FKB) as (_ & FK5).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.frameA_munch F A1 m m1 _ G PS SK MU WM
                ltac:(geo_open01 G; dj01) ltac:(geo_open01 G; dj01)) as (PS1 & SK1).
    exists w, j40.
    split; [exact PS1|]. split; [exact SK1|].
    split; [eapply rw_cells_transport; [exact BW| exact MU| exact WM| geo_open01 G; dj01]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_eqaddrA;
            [eapply rw_cells_transport; [exact BR| exact MU| exact WM| geo_open01 G; dj01]| lia]|].
    split; [exact Z4|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_eqaddrA;
      [eapply rw_cells_transport; [exact FK5| exact MU| exact WM|]| lia].
    assert (S55 : cells_size (skipn 1 fkband) = 55%nat) by reflexivity. rewrite S55.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from]. lia.
  Qed.

  (** (2) a step keeping the client addresses outside V (presFA F (winVA F)): the stage, dsl_flag, dsl_u8 *)
  Lemma frame01_presF : forall F w j40 (m m' : mem),
    actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> frame01 F w j40 m -> frame01 F w j40 m'.
  Proof.
    intros F w j40 m m' AS S1 L2 PR (PS & ((j1 & C1') & (j2 & C2) & (j3 & C3) & (j4 & C4) & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4)
                                    & BW & BR & SB4 & SB5).
    pose proof AS as (A32 & ALO & ALS & _ & _ & FR32 & _ & _ & _ & FKA & (cf & INF & VSZ) & _ & _ & _ & VIM & _ & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (IH0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (F0 : 0 <= ac_fr F) by lia.
    assert (VT : V_A F + A_V_SIZE <= ac_sp F) by (unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia).
    assert (SS0 : 0 <= ac_s1 F) by (unfold ARM_STACK_A in *; lia).
    assert (S8 : forall k, k mod 8 = 0 -> (ac_s1 F + k) mod 8 = 0)
      by (intros k Hk; rewrite S1; clear - A32 Hk; Z.div_mod_to_equations; lia).
    assert (CL1 : forall a, ac_s1 F + 112 <= a < ac_s1 F + 536 -> aclientA AI F (winVA F) a)
      by (intros a Ha; unfold aclientA; left; split; [lia| unfold winVA; lia]).
    assert (INB : forall a', ac_fr F + 32 <= a' < ac_fr F + 480 -> exists b, In b (ac_fk F)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= a'
                     < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b).
    { intros a' Ha'. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. lia. }
    assert (CLL : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> aclientA AI F (winVA F) a).
    { intros a Ha. unfold aclientA. right; right; left. destruct (INB a Ha) as (b & Hb & Hr). exists b.
      split; [exact Hb|]. split; [exact Hr| unfold winVA, V_A, A_V_OFF; lia]. }
    assert (CLS : forall k len, k mod 8 = 0 -> 112 <= k -> k + len <= 536 -> 0 < len ->
       forall a, SHO (ac_s1 F + k) <= a < SHO (ac_s1 F + k) + Z.of_nat (nshz (ac_s1 F + k) len) -> aclientA AI F (winVA F) a).
    { intros k len K8 K1 K2 K3 a Ha.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.client_shA AI F (winVA F) (ac_s1 F + k) len a);
        [lia| apply S8; exact K8| exact K3| | exact Ha].
      intros a' Ha'. split; [left; lia| unfold winVA; lia]. }
    assert (SH4 : SHO (ac_fr F + 32) = SHO (ac_fr F) + 4).
    { replace (ac_fr F + 32) with (ac_fr F + 8 * 4) by lia. unfold shadow_of.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by (clear - FR32 F0; Z.div_mod_to_equations; lia). lia. }
    assert (NS : Z.of_nat (nshz (ac_fr F + 32) 448) = 56)
      by (rewrite A_minvA.nshz_val by lia; clear - FR32 F0; Z.div_mod_to_equations; lia).
    assert (CLB : forall a, SHO (ac_fr F) + 4 <= a < SHO (ac_fr F) + 60 -> aclientA AI F (winVA F) a).
    { intros a Ha.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.client_shA AI F (winVA F) (ac_fr F + 32) 448 a);
        [lia| clear - FR32 F0; Z.div_mod_to_equations; lia| lia| | rewrite SH4, NS; lia].
      intros a' Ha'. split; [right; exact (INB a' ltac:(lia))| unfold winVA, V_A, A_V_OFF; lia]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_presF; [| | exact L2| exact VT| exact PR| exact PS]; lia|].
    split.
    { unfold scrkA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4.
      split; [exists j1; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| exact C1'|]; intros a Ha; apply CL1;
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
      split; [exists j2; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| exact C2|]; intros a Ha; apply CL1;
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
      split; [exists j3; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| exact C3|]; intros a Ha; apply CL1;
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
      split; [exists j4; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| exact C4|]; intros a Ha; apply CL1;
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.shz0_presF; [exact PR| exact Z1| apply CLS; first [reflexivity| lia]]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.shw_presF; [exact PR| exact W1| apply CLS; first [reflexivity| lia]]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.shz0_presF; [exact PR| exact Z2| apply CLS; first [reflexivity| lia]]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.shw_presF; [exact PR| exact W2| apply CLS; first [reflexivity| lia]]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.shz0_presF; [exact PR| exact Z3| apply CLS; first [reflexivity| lia]]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.shw_presF; [exact PR| exact W3| apply CLS; first [reflexivity| lia]]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.shz0_presF; [exact PR| exact Z4| apply CLS; first [reflexivity| lia]]|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.shw_presF; [exact PR| exact W4| apply CLS; first [reflexivity| lia]]. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| exact BW|]; intros a Ha; apply CLL;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| exact BR|]; intros a Ha; apply CLL;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| exact SB4|]; intros a Ha; apply CLB;
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha; lia|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| exact SB5|]; intros a Ha; apply CLB.
    assert (S55 : cells_size (skipn 1 fkband) = 55%nat) by reflexivity. rewrite S55 in Ha. lia.
  Qed.

  (** (3) +0x2b90: *destLen := cap *)
  Lemma frame01_store : forall F A1 w w' j40 (m m' : mem),
    geoA F A1 -> frame01 F w j40 m ->
    munch [(ac_fr F + 32, ac_fr F + 32 + 8)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_fr F + 32) [C8 w'] -> frame01 F w' j40 m'.
  Proof.
    intros F A1 w w' j40 m m' G (PS & SK & BW & BR & SB4 & SB5) MU WM CW.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.frameA_munch F A1 m m' _ G PS SK MU WM
                ltac:(geo_open01 G; dj01) ltac:(geo_open01 G; dj01)) as (PS1 & SK1).
    split; [exact PS1|]. split; [exact SK1|]. split; [exact CW|].
    split; [eapply rw_cells_transport; [exact BR| exact MU| exact WM| geo_open01 G; dj01]|].
    split; [eapply rw_cells_transport; [exact SB4| exact MU| exact WM| geo_open01 G; dj01]|].
    eapply rw_cells_transport; [exact SB5| exact MU| exact WM|].
    assert (S55 : cells_size (skipn 1 fkband) = 55%nat) by reflexivity. rewrite S55.
    geo_open01 G; dj01.
  Qed.

  (** compress's footprint context (Seg.AU_A01_walk.au01_ctx) at the arm's context *)
  Lemma ctx01_of : forall F RNG D DO,
    actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    fpA F RNG -> 0 < D < 2^64 -> 0 < DO < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_ctx RNG (ac_sp F)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
      D DO (ac_fr F + 32) (SHO (ac_fr F)).
  Proof.
    intros F RNG D DO AOK ES1 ETOP FP DR DOR.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FFRS) as (SB0 & SB1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FFR) as (FR0 & FR1).
    destruct OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (EI & EO & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.frsh_below_spA F AOK) as SBSP.
    assert (SHB0 : SHO (ac_fr F) = ac_fr F / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
      by apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    unfold ARM_STACK_A in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_ctx.
    assert (CI0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE + 1200 <= 2^64)
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    assert (CO0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE + 1224 <= 2^64)
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    assert (CIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE + 1200 <= SHO (ac_fr F) + 4).
    { rewrite SHB0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      clear - FR0. Z.div_mod_to_equations. lia. }
    assert (COS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE + 1224 <= SHO (ac_fr F) + 4).
    { rewrite SHB0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      clear - FR0. Z.div_mod_to_equations. lia. }
    assert (IMI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
                     + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo))
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    assert (IMO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
                     + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo))
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [left; lia|]. split; [right; lia|]. split; [right; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [rewrite EI; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]|].
    split; [rewrite EO; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia].
  Qed.
End Frame01.

(** destLen's slot (s1 + 80 = ArmStmtA.slots_ctxA's ta_dlen = F + 32) *)
Lemma slot80_01 : forall F (m : mem), pslotsA F m -> rw_cells psegs m (ac_s1 F + 80) [C8 (wz (ac_fr F + 32))].
Proof.
  intros F m (sl & CTX & R1 & _ & _ & _).
  unfold slots_ctxA in CTX. cbv zeta in CTX.
  destruct CTX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E80 & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R1.
  assert (K8 : forall z, cells_size [C8 (Z_to_bv 64 z)] = 8%nat) by (intros; reflexivity).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.map_cells_nthA _ 8
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1 sl) 10 m _ K8
                ltac:(cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1 length]; lia) R1) as S80.
  cbn [nth OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1] in S80.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1 in S80.
  rewrite E80 in S80.
  replace (ac_s1 F + 0 + Z.of_nat 8 * Z.of_nat 10) with (ac_s1 F + 80) in S80 by lia.
  exact S80.
Qed.

(**     copy (Pf/AU_A26_proof.v l.92; 11-15 Both DUA/Sp/A26_tailA.v l.93): the scratch's last four blocks are fixed by the arena *)
Lemma last4_inj01 : forall {X} (l1 l2 : list X) a b c e a' b' c' e',
  l1 ++ [a; b; c; e] = l2 ++ [a'; b'; c'; e'] -> e = e' /\ c = c' /\ b = b' /\ a = a'.
Proof.
  intros X l1 l2 a b c e a' b' c' e' E.
  replace (l1 ++ [a; b; c; e]) with ((((l1 ++ [a]) ++ [b]) ++ [c]) ++ [e]) in E by (rewrite <- !app_assoc; reflexivity).
  replace (l2 ++ [a'; b'; c'; e']) with ((((l2 ++ [a']) ++ [b']) ++ [c']) ++ [e']) in E
    by (rewrite <- !app_assoc; reflexivity).
  apply app_inj_tail in E as [E Ee]. apply app_inj_tail in E as [E Ec]. apply app_inj_tail in E as [E Eb].
  apply app_inj_tail in E as [_ Ea]. auto.
Qed.

Lemma AU1_ENTRY_arm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_ENTRY = A_ARM_ENTRY 1.
Proof. vm_compute. reflexivity. Qed.

(** the model's bound cap is the walk's min *)
Lemma capmin01 : forall x, (if Z.of_N SC_OUT <? x then Z.of_N SC_OUT else x) = Z.min x 16384.
Proof. intros x. change (Z.of_N SC_OUT) with 16384. destruct (Z.ltb_spec 16384 x); lia. Qed.

Local Ltac retpc01 X := rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even X)
  by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).

Section HeadAU01.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  (**        's stage site (         ) *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt librep hp AI glob_shzA.

  (** what the head hands to compress / compress2's call point +0x2bac (AU1_RET_F2): the arm's context and entry state
      (F, RNG0, d0, m0), the model's call piece a1A_callM with the read flag f2, the level lv (lvb mod 11), the cap dlen and
      the staged input inb, at the call memory m: the invariant (MemInvAo, the scratch statics), the arm-level preservation
      from m0, the meter from d0, the frame facts (frame01, destLen = dlen), the staged bytes at sc_in's payload, the register
      file (s2 = n, s3 = lvb, s4 = 2, s5 = &destLen, s6 = 1, s7 = F's shadow, s8 = 1, s10 = V, s11 = V + 576, s0 kept) *)
  Definition callk01 (F : actxA) (RNG0 : footprint) (d0 : DS) (m0 : mem) (s : PStateA)
      (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop) (s0 : word) : Prop :=
    forall (f2 : bool) (lv : N) (lvb dlen : Z) (inb : list Z) (d : DS) (RNG : footprint) (m : mem) (c : vmc)
           (LA LBL : list ablk3) (errv : word) (A1 A2 : Z) (j40 : list byte)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG -> fpA F RNG ->
      MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      presFA AI F (winArmA F) m0 m -> mfA 0 d0 d -> dinv d -> d_pc d <= d_fe d -> Mem.mem_inv psegs m ->
      rw_cells psegs m AddrAU.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegs m AddrAU.d_sc_out [C8 (wz (A2 + 16))] ->
      0 < A1 + 16 < 2^64 -> 0 < A2 + 16 < 2^64 ->
      frame01 F (wz dlen) j40 m ->
      Mem.bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
      0 <= dlen <= 16384 -> 0 <= lvb < 256 -> Z.of_N lv = lvb mod 11 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A1_modelA.a1A_callM RESV f2 lv dlen inb d) s Q
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_sp F)) (wz (Z.b2z f2))
                 x11 x12 x13 x14 x15 x16 x17 (wz (zlength inb)) (wz lvb) (wz 2) (wz (ac_fr F + 32)) (wz 1)
                 (wz (SHO (ac_fr F))) (wz 1) x25 (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_F2) fc None m (seg_rom psegs)).

  (** the head from +0x2b90 (s3 = the cap dlen): *destLen := dlen ; dsl_choice(11) ; dsl_flag ; the call point *)
  Lemma dset01 : forall (F : actxA) (RNG0 RNG : footprint) (m0 : mem) (d0 : DS) (c0 : vmc) (LA LBL : list ablk3) (errv : word)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z)
      (inb : list Z) (dlen : Z) (w : word) (j40 : list byte) (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop)
      (s0 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d0 LA LBL (pws c0)
      (ac_sp F) [] 0 d s m c [] errv ->
    actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    fpA F RNG -> 0 < zlength (d_prog d) -> geoA F A1 ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 < A2 + 16 < 2^64 ->
    frame01 F w j40 m ->
    Mem.bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    0 <= dlen <= 16384 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    callk01 F RNG0 d0 m0 s Q s0 ->
    implMDA RNG (bindD (dsl_choice 11) (fun lv => bindD dsl_flag (fun f2 =>
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A1_modelA.a1A_callM RESV f2 lv dlen inb)) d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
               (wz (zlength inb)) (wz dlen) (wz 2) (wz (ac_fr F + 160)) (wz 1) (wz (SHO (ac_fr F))) (wz 1) x25
               (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_DSET) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m0 d0 c0 LA LBL errv d s m c LA0 p1 p2 p3 p4 A1 A2 A3 A4 inb dlen w j40 Q
           s0 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 FR fc
           AX AOK S1SP S1TOP FP NP G ELA A2R FR0 BY FB INL DLR FPK FRM KC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.geo_linA F A1 G)
      as (GL0 & GL1 & GL2 & GL3 & GL4 & _ & GL6 & GL7).
    pose proof G as G'. geo_open01 G'.
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof AX as (MO & _). cbn [app] in MO.
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof FR0 as (PS & SK & BW & BR & SB4 & SB5).
    pose proof (slot80_01 F m PS) as S80. rewrite S1SP in S80.
    assert (A1R : 0 < A1 + 16 < 2^64) by lia.
    assert (L47 : ac_s1 F + 536 <= 2^47) by lia.
    assert (LENB : Z.of_nat (length (to_bytes inb)) <= 8192)
      by (unfold to_bytes; rewrite length_map; unfold zlength in INL; exact INL).
    (* ==== +0x2b90: destLen := dlen (au01_d) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_d FR fc (ac_sp F) (V_A F) (ac_fr F)
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
              (A1 + 16) (A2 + 16) (ac_fr F + 32) _ RNG m dlen w).
    { exact (ctx01_of F RNG (A1 + 16) (A2 + 16) AOK S1SP S1TOP FP A1R A2R). }
    { lia. }
    { exact MI. }
    { exact S80. }
    { exact BW. }
    intros m1 MU1 WM1 MI1 CD1. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    pose proof (frame01_store F A1 w (wz dlen) j40 m m1 G FR0 MU1 WM1 CD1) as FR1.
    assert (BY1 : Mem.bytes_at psegs m1 (A1 + 16) (to_bytes inb)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.bytes_at_munchD; [exact BY| exact MU1|].
      dj01. }
    assert (AXB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d0 LA LBL (pws c0)
                    (ac_sp F) [] 0 d s m1 c [] errv
                  /\ presFA AI F (winArmA F) m m1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeepA [] m m1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.ax8A_bandA; try eassumption.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.band_ivsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [lia| left; lia]).
      - cbn [disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size]. repeat split; first [left; lia| right; lia]. }
    destruct AXB as (AX1 & _ & _).
    (* ==== dsl_choice(11): one dsl_u8 (A1_axA.ax8A_u8cM) ==== *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_axA.ax8A_u8cM librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
              F RNG m0 d0 d0 LA LBL (pws c0) (ac_sp F) [] 0 d s m1 c [] errv 11%N);
      [ exact AX1 | exact AOK | exact FP | exact NP | lia | lia | unfold ARM_STACK_A in *; lia | ].
    intros m2 y1 y11 y12 y13 y14 y15 AX2 KS2 MU2 WM2 UV2.
    pose proof (frame01_presF AI F (wz dlen) j40 m1 m2 AOK S1SP L47 (proj2 KS2) FR1) as FR2.
    assert (BY2 : Mem.bytes_at psegs m2 (A1 + 16) (to_bytes inb)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.bytes_at_munchD; [exact BY1| exact MU2|].
      dj01. }
    set (lvb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c (to_bytes (d_prog d))) in *.
    assert (LVB : 0 <= lvb < 256) by apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range.
    rewrite UV2.
    set (d2 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) in *.
    assert (NP2 : 0 < zlength (d_prog d2))
      by (subst d2; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.u8DA_progA; exact NP).
    (* ==== +0x2ba0: s3 := lvb ; dsl_flag(V) ==== *)
    retpc01 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_LV.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_s3 FR fc (ac_sp F) (V_A F) _ RNG m2
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_LV
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_F2 AddrAU.f_dsl_flag);
      [right; right; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_axA.ax8A_flagM librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
              F RNG m0 d0 d0 LA LBL (pws c0) (ac_sp F) [] 0 d2 s m2 _ [] errv);
      [ exact AX2 | exact AOK | exact FP | exact NP2 | lia | unfold ARM_STACK_A in *; lia | ].
    intros m3 x1' x5' x11' x12' x13' x14' x15' x16' x17' AX3 MU3 WM3 PR3.
    pose proof (frame01_presF AI F (wz dlen) j40 m2 m3 AOK S1SP L47 PR3 FR2) as FR3.
    assert (BY3 : Mem.bytes_at psegs m3 (A1 + 16) (to_bytes inb)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.bytes_at_munchD; [exact BY2| exact MU3|].
      dj01. }
    retpc01 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_F2.
    (* ==== the call point: callk01 ==== *)
    pose proof AX3 as (MO3 & _ & _ & _ & PR03 & _ & _ & _ & _ & MF3 & DI3 & _). cbn [app] in MO3.
    pose proof MO3 as (_ & _ & WF3 & _ & SCR3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI3 & _).
    pose proof (vw_cur _ WF3) as (_ & PCFE3 & _).
    pose proof SCR3 as (_ & _ & _ & _ & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA' & CIN3 & COUT3 & _).
    rewrite ELA in ELA'. destruct (last4_inj01 _ _ _ _ _ _ _ _ _ _ ELA') as (E1 & E2 & _).
    injection E1 as _ EA1. injection E2 as _ EA2. subst A1' A2'.
    eapply KC.
    - exact FPK.
    - exact FP.
    - exact MO3.
    - exact PR03.
    - exact MF3.
    - exact DI3.
    - exact PCFE3.
    - exact MI3.
    - exact CIN3.
    - exact COUT3.
    - exact A1R.
    - exact A2R.
    - exact FR3.
    - exact BY3.
    - exact FB.
    - exact INL.
    - exact DLR.
    - exact LVB.
    - rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    - exact FRM.
  Qed.

  (** THE HEAD: from the op-table target +0x1378 (A_ARM_ENTRY 1, the loop's file with s1 = sp) to the call point, the model's
      a1A_bodyM (the scratch test passed) consumed up to a1A_callM *)
  Lemma head01 : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3)
      (errv : word) (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> pslotsA F m -> pscratchA F m ->
    dinv d -> arm_roomA d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    callk01 F RNG d m s Q s0 ->
    implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A1_modelA.a1A_bodyM RESV d) s Q
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_sp F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
               (wz (V_A F + 192)) (wz (ac_fr F + 160)) (wz 1) (wz (SHO (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576))
               t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv Q ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc
           AOK S1SP S1TOP FP MO PSL PSC DI ROOM FRM KC.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOKs as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    fold (LBa F LA LBL) in HP.
    pose proof SCR as (ZIN & ZOUT & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & CIN & COUT & _).
    assert (INA1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    assert (INA2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ INA1))
      as (BA1 & _ & BA1').
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ INA2))
      as (BA2 & _ & BA2').
    cbn in BA1, BA1', BA2, BA2'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BA1, BA2.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP INA1) as (B1 & _ & T1).
    unfold ab3_addr, ab3_size in B1, T1. cbn [fst snd] in B1, T1.
    assert (GEO : geoA F A1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.geo_entryA; [exact AOKs| exact S1SP| exact S1TOP| exact HP| exact INA1]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.geo_linA F A1 GEO)
      as (GL0 & GL1 & GL2 & GL3 & GL4 & _ & GL6 & GL7).
    pose proof GEO as G'. geo_open01 G'.
    assert (A1R : 0 < A1 + 16 < 2^64) by lia.
    assert (A2R : 0 < A2 + 16 < 2^64) by lia.
    assert (L47 : ac_s1 F + 536 <= 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.frsh_below_spA F AOKs) as SBSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.ax8A_entry librep hp AI glob_shzA F RNG d s m c LA LBL errv
                  AOKs (proj1 ROOM) DI MO) as AX0.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A1_modelA.a1A_bodyM.
    (* ==== +0x1378: destLen's shadow := 0 ; sc_in / sc_out non-NULL ; rc := 2 ; stage_bytes(V, sc_in, 0x2000, 1) ==== *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.arm2_slotsA F m PSL) as (S440 & S424 & _ & _ & _).
    rewrite S1SP in S440, S424.
    destruct OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (EI & EO & _).
    pose proof PSC as (_ & _ & _ & _ & _ & FKB & _).
    destruct (fkband_split01 m _ FKB) as ((b4 & SB4) & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_e FR fc (ac_sp F) (V_A F) (ac_fr F)
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
              (A1 + 16) (A2 + 16) (ac_fr F + 32) _ RNG m b4).
    { exact (ctx01_of F RNG (A1 + 16) (A2 + 16) AOKs S1SP S1TOP FP A1R A2R). }
    { exact MI. }
    { exact SB4. }
    { exact S440. }
    { rewrite EI. exact CIN. }
    { exact S424. }
    { rewrite EO. exact COUT. }
    intros m1 MU1 WM1 MI1 Z4. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    destruct (frame01_entry F A1 m m1 GEO PSL PSC MU1 WM1 Z4) as (w & j40 & FR1).
    assert (AXB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m d d LA LBL (pws c)
                    (ac_sp F) [] 0 d s m1 c [] errv
                  /\ presFA AI F (winArmA F) m m1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeepA [] m m1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.ax8A_bandA; try eassumption.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.band_ivsA.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [lia| right; lia]).
      - cbn [disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size]. repeat split; first [left; lia| right; lia]. }
    destruct AXB as (AX1 & _ & _).
    assert (DSI : AddrAU.d_sc_in + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (CIN1 : rw_cells psegs m1 AddrAU.d_sc_in [C8 (wz (A1 + 16))]).
    { eapply rw_cells_transport; [exact CIN| exact MU1| exact WM1|].
      cbn [disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      change (Z.of_nat 8) with 8. clear - DSI GL0. Z.div_mod_to_equations. repeat split; first [left; lia| right; lia]. }
    (* ==== stage_bytes(V, sc_in, 8192, K_RAW) (Pf.AU_A26_stage.stage26) ==== *)
    change (wz AddrAU.f_stage_bytes) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.A_STAGE).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A26_stage.stage26 librep hp AI glob_shzA LR_FRAME STAGE F RNG m d d LA LBL
              (pws c) (ac_sp F) [] 0 d s m1 c errv (A1 + 16));
      [ exact AX1 | exact AOKs | exact FP | exact (proj2 ROOM) | lia | exact CIN1 | lia | lia
      | exact (scr_in01 LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA)
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A, ARM_STACK_A; lia
      | clear - A32; Z.div_mod_to_equations; lia
      | vm_compute; reflexivity
      | exact FRM | ].
    intros inb d2 RNG2 m2 c2 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 FR2 fc2 FPK2 AX2 MVH MVA DK INL IBY0 BY2 FC2 PR2 WM2.
    cbv beta zeta.
    retpc01 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_ST.
    assert (FP2 : fpA F RNG2)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG2); [exact AOKs| exact HP| exact FPK2| exact FP]).
    assert (NP2 : 0 < zlength (d_prog d2)) by (destruct DK as (KPg & _); rewrite KPg; exact (proj2 ROOM)).
    assert (NN : 0 <= zlength inb) by (unfold zlength; lia).
    assert (LENB : Z.of_nat (length (to_bytes inb)) <= 8192)
      by (unfold to_bytes; rewrite length_map; unfold zlength in INL; exact INL).
    pose proof (frame01_presF AI F w j40 m1 m2 AOKs S1SP L47 PR2 FR1) as FR2'.
    (* ==== +0x13b0: s2 := n ; compressBound(n) ; +0x13b8: s3 := bound ; dsl_flag(V) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_b FR2 fc2 (ac_sp F) (V_A F)).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.compressBound_seg_r2_proof.compressBound_seg_r2_proof (rc := rc));
      [lia|].
    intros y11 y12 y13.
    retpc01 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_BD.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_s3 FR2 fc2 (ac_sp F) (V_A F) _ RNG2 m2
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_BD
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_F1 AddrAU.f_dsl_flag); [left; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_axA.ax8A_flagM librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
              F RNG2 m d d LA LBL (pws c) (ac_sp F) [] 0 d2 s m2 c2 [] errv);
      [ exact AX2 | exact AOKs | exact FP2 | exact NP2 | lia | lia | ].
    intros m3 x1' x5' x11' x12' x13' x14' x15' x16' x17' AX3 MU3 WM3 PR3.
    pose proof (frame01_presF AI F w j40 m2 m3 AOKs S1SP L47 PR3 FR2') as FR3.
    assert (BY3 : Mem.bytes_at psegs m3 (A1 + 16) (to_bytes inb)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.bytes_at_munchD; [exact BY2| exact MU3|]. dj01. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD_keep d2) as (KP3 & _).
    assert (NP3 : 0 < zlength (d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d2))))
      by (rewrite KP3; exact NP2).
    assert (BDR : 0 <= Deflate.compressBound_m (zlength inb) < 2^64).
    { rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.compressBound_seg_r2_proof.cbound_eqA (zlength inb) ltac:(lia)).
      rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    retpc01 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_F1.
    destruct (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d2)) eqn:EF1.
    - (* ==== +0x13c4, the flag set: s3 := min(bound, 0x4000) ==== *)
      cbv beta.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_g1 FR2 fc2 (ac_sp F) (V_A F) (ac_fr F) _ RNG2 m3 1
                (Deflate.compressBound_m (zlength inb))); [lia| lia| exact BDR|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      rewrite capmin01.
      eapply (dset01 F RNG RNG2 m d c LA LBL errv _ s m3 _ LA0 p1 p2 p3 p4 A1 A2 A3 A4 inb _ w j40 Q s0);
        [ exact AX3 | exact AOKs | exact S1SP | exact S1TOP | exact FP2 | exact NP3 | exact GEO | exact ELA | exact A2R
        | exact FR3 | exact BY3 | exact IBY0 | exact INL | lia | exact FPK2 | exact FC2 | exact KC ].
    - (* ==== +0x13c4, the flag clear: dsl_bounded(SC_OUT) = two dsl_u8 and the mod 16385 (Pf.AU_A01_bnd.au01_bnd) ==== *)
      cbv beta.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_g0 FR2 fc2 (ac_sp F) (V_A F) (ac_fr F)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_bnd.au01_bnd librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
                F RNG2 m d d LA LBL (pws c) (ac_sp F) [] 0 _ s m3 _ [] errv SC_OUT);
        [ exact AX3 | exact AOKs | exact FP2 | exact NP3 | lia | lia | ].
      intros m4 lo hi y1 y11' y12' y13' y14' y15' AX4 KS4 MU4 WM4 LOR HIR CUTE.
      cbv beta.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
      retpc01 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_U2.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.au01_u2 FR2 fc2 (ac_sp F) (V_A F) (ac_fr F) _ RNG2 m4 lo hi);
        [exact LOR| exact HIR|].
      intros y10'' y11'' y12''.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      assert (CC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_bounded.cap_clamp (Z.of_N SC_OUT) + 1 = 16385) by (vm_compute; reflexivity).
      rewrite CC in CUTE. rewrite CUTE.
      pose proof (frame01_presF AI F w j40 m3 m4 AOKs S1SP L47 (proj2 KS4) FR3) as FR4.
      assert (BY4 : Mem.bytes_at psegs m4 (A1 + 16) (to_bytes inb)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.bytes_at_munchD; [exact BY3| exact MU4|]. dj01. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedD_prstep SC_OUT
                  (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d2))) as (pc4 & r4 & E4 & _).
      assert (NP4 : 0 < zlength (d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA SC_OUT
                                               (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d2))))))
        by (rewrite E4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.upd_pr_prog; exact NP3).
      pose proof (Z.mod_pos_bound (lo + 256 * hi) 16385 ltac:(lia)) as DLR.
      eapply (dset01 F RNG RNG2 m d c LA LBL errv _ s m4 _ LA0 p1 p2 p3 p4 A1 A2 A3 A4 inb _ w j40 Q s0);
        [ exact AX4 | exact AOKs | exact S1SP | exact S1TOP | exact FP2 | exact NP4 | exact GEO | exact ELA | exact A2R
        | exact FR4 | exact BY4 | exact IBY0 | exact INL | lia | exact FPK2 | exact FC2 | exact KC ].
  Qed.
End HeadAU01.
