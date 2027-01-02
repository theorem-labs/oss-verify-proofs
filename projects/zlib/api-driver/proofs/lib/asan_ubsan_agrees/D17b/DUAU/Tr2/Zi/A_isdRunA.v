(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   PATHS (             ,                     ): the Both package's AU21e.LibA / AU21e.Spec modules are      's LibA / Spec (LibA/Shadow KHIGH, Spec/AsanEmbed ASHOFF / shad: definitions identical); paths only.
   EDITS (             ,                    ): absolute 11-15 addresses in comments written as symbol + offset (comments only). *)
(* BOTH-image text                         (mmap-port,           ; my owner row): the both twin of the ASan
   DUA/Zi/A_isdRunA.v, whose header follows. Module paths moved to Both where the both text exists
   (                 ); judged by hand: the stack budget below sp, 240 on ASan, is 256 on both (the both
   A_isdF re-states it: 80 + Both CkAIface.CK_ADLER32Z_STACK = 80 + 176); 1 such place(s) here. *)
(*         (ASan arm 16's contract, r0           ): the machine from updatewindow's entry to inflateSetDictionary's
   return when the window is SET (A_isdA's case W), the twin of U's H_isdRunU.isd_uw_win_run: pc-inflate's laid
   A_updwinF.auwA_enterW_ok and A_uwFromWinF.auwA_from_win_ok (with mmap-port's __asan_memcpy, asan_memcpy_run6aR_ok)
   at inflateSetDictionary's sp - 80, then A_isdF.isdA_uw_ok (havedict = 1, Z_OK). updatewindow's geometry and
   footprint come from A_isdF's (isd_uw_geoA / isd_uw_fpA). Also isd_to_uwA, the body from the checks' end to
   updatewindow's entry, which cases W, D and G (A_isdA2-4) share. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAShadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinFW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwFromWinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA.   (* both: the walk's proofs are in A_updwinFW *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

(** updatewindow's geometry and footprint at inflateSetDictionary's sp - 80 *)
Lemma isd_uw_geoA : forall SP lo pv S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_geo SP lo pv S -> lo + 4320 <= SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_geo (SP - 80) lo pv S.
Proof.
  intros SP lo pv S (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16) LOS LOH.
  unfold uwA_geo, AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
  unfold amem_rng, HIGHMEM_LO, SHB in *.
  split; [lia|]. split; [clear - G2; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
  split; [exact G5|]. split; [exact G6|]. split; [exact G7|]. split; [lia|]. split; [exact G10|]. split; [exact G11|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact G14| exact G16].
Qed.

Lemma isd_uw_fpA : forall RNG SP lo pv S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_geo SP lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_fp RNG SP pv S -> lo + 4320 <= SP ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (SP - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_fp RNG (SP - 80) pv S.
Proof.
  intros RNG SP lo pv S GEO (F1 & F2 & F3 & F4 & F5 & F6) LOS RSL.
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & _ & _ & _ & G10 & G11 & _).
  unfold uwA_fp, AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
  split; [exact F1|]. split; [eapply rng_sub; [exact RSL| lia| lia]|].
  split; [eapply rng_sub; [exact F3| lia| lia]|].
  split; [eapply rng_sub; [exact F4| |]; unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia|].
  split; [eapply rng_sub; [exact F5| lia| lia]|].
  eapply rng_sub; [exact F6| |]; unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    Z.div_mod_to_equations; lia.
Qed.

(** the shadow of the heap struct S lies apart from the shadow of the memcpy window below the frames *)
Lemma isd_sh_apartA : forall SP lo S, 0 <= S -> S mod 8 = 0 -> (S + 7176 <= lo \/ SP <= S) -> lo + 4320 <= SP ->
  0 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S + 897 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (SP - 4288) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (SP - 192) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S.
Proof.
  intros SP lo S S0 S8 SA LOS L0. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

(** a slice's shadow at a memory that kept every shadow byte (any alignment) *)
Lemma shz_keep_allR : forall (m m' : mem) P len, 0 <= P -> 0 < len -> P + len <= 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  (forall a, 0 <= a < 2^47 -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' P len HP Hl HT (r & Hr & H) AG. exists r. split; [exact Hr|]. unfold u8ro in *.
  eapply ZiRepLawsA.bytes_keepK; [exact H|].
  assert (LEN : length (shz_bytes P len r) = nshz P len).
  { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
    pose proof (nshz_pos P len HP Hl). lia. }
  intros x Hx. rewrite LEN in Hx. unfold nshz, shadow_of in Hx.
  rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  assert (E : shadow_of (8 * (x - SHB)) = x).
  { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. lia. }
  rewrite <- E. apply AG. unfold SHB in *. Z.div_mod_to_equations. lia.
Qed.

Lemma shz0_keep_allR : forall (m m' : mem) P len, 0 <= P -> 0 < len -> P + len <= 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  (forall a, 0 <= a < 2^47 -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' P len HP Hl HT H AG. unfold shz0, u8ro in *.
  eapply ZiRepLawsA.bytes_keepK; [exact H|].
  intros x Hx. rewrite repeat_length in Hx. unfold nshz, shadow_of in Hx.
  rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  assert (E : shadow_of (8 * (x - SHB)) = x).
  { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. lia. }
  rewrite <- E. apply AG. unfold SHB in *. Z.div_mod_to_equations. lia.
Qed.

(** asan_win reads the shadow window's writability only (A_stgTA.asan_win_wmonoS's text) *)
Lemma asan_win_wmonoR : forall (m m' : mem) P n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m' P n.
Proof.
  intros m m' P n (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) WM. split; [exact AR|]. split; [exact NB|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  exact (wr_at_transport psegs m m' _ _ SW WM).
Qed.

(** three writes in sequence, inside one footprint *)
Lemma munch3R : forall W W1 W2 W3 (m0 m1 m2 m3 : mem),
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W1 x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W2 x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W3 x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W1 m0 m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W2 m1 m2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W3 m2 m3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m0 m3.
Proof.
  intros W W1 W2 W3 m0 m1 m2 m3 H M1 M2 M3 a Ha. destruct (H _ Ha) as (O1 & O2 & O3).
  rewrite (M3 a O3), (M2 a O2), (M1 a O1). reflexivity.
Qed.

(** hide a fact's disjunctions from lia (they make it exponential); a disjointness goal's list, computed *)
Local Ltac hideR H := let T := type of H in change (id T) in H.
Local Ltac unhideR H := unfold id in H.
Local Ltac djR := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].

Section Tail.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** from updatewindow's entry (window set) to inflateSetDictionary's return with Z_OK *)
Lemma isd_win_tailA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (SP lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (junk : list byte) (mode last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (wbits wsize whave wnext W e copy : Z) (bs dcb : list byte)
    (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y22 y23 y28 y29 y30 y31
       : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_geo SP lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_fp RNG SP pv S -> lo + 4320 <= SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (SP - lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_tpre m lo SP pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 mode last wrap hd fl dm ck rqw ipad ->
  rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP - 192) AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz S)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m S wbits wsize whave wnext W ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) bs] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
  0 <= wbits <= 15 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
  0 <= copy < 2 ^ 31 -> copy <= e -> e < 2 ^ 64 ->
  (0 < copy -> 0 < e - copy) ->   (* both: A_updwinStmt edition 3's premise of auwA_from_win (`end - n` is not NULL) *)
  0 < W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= lo \/ SP <= W) ->
  (W + 2 ^ wbits <= S \/ S + 7176 <= W) -> (copy = 0 \/ W + 2 ^ wbits <= e - copy \/ e <= W) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W (2 ^ wbits) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m W (2 ^ wbits) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG W (2 ^ wbits) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG W (2 ^ wbits) ->
  (e <= lo \/ SP <= e - copy) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (e - copy) copy ->
  (0 < copy ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (e - copy) copy /\ (e <= S \/ S + 7176 <= e - copy)
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) copy /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m (e - copy) copy
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (e - copy) copy) ->
  (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (wh' wn' : Z) (bs' : list byte),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_out wbits wsize whave wnext copy bs dcb = (wh', wn', bs') ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SP - 4288, SP - 80); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (SP - 4288), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (SP - 192)); (S + 24, S + 28); (S + 68, S + 96);
            (W, W + 2 ^ wbits)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP - 192) AM_STK ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isd_cellsA pv mode last wrap 1 fl dm ck rqw ipad) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S 7176 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m' S wbits (2 ^ wbits) wh' wn' W ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) bs'] ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SP) x3 x4 t0 t1 t2 x8 x9 (wz 0) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.A_ISD_RA_UW) (wz (SP - 80)) x3 x4 y5 y6 y7 (wz (S + 8)) y9 (wz pv) (wz e) (wz copy) y13 y14 y15 y16
             y17 y18 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz S) (wz (Z.shiftr (S + 8) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) y22 y23 x24 x25 x26 x27 y28 y29 y30 y31)
        F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.A_UW) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc SP lo pv S Q m junk mode last wrap hd fl dm ck rqw ipad wbits wsize whave wnext W e copy bs dcb
    x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y22 y23 y28 y29 y30 y31
    GEO FP LOS LOH RSL TP RT SZW PS SZP SC WC BYC LC WB WS WH WN CP CE EB ENZ W0 WI WAM WAP WSA WDA SZ0W AWW RW WSRW EAP RCP
    CPF K.
  pose proof (isd_uw_geoA SP lo pv S GEO LOS LOH) as UG.
  pose proof (isd_uw_fpA RNG SP lo pv S GEO FP LOS RSL) as UF.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  destruct TP as (ST & MI & FR & HC & SZS & MR & WR & LR & HR & FLR & DMR & CKR). unfold isdA_frame in FR.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold HIGHMEM_LO in LOH.
  (* the arithmetic facts, each from its own premises; every disjunction then hidden from lia *)
  assert (PVB : 0 < pv /\ pv + 112 <= 2^47) by (clear - G5 G7; unfold amem_rng, HIGHMEM_LO, SHB in G7; lia).
  assert (SB : 0 < S /\ S + 7176 <= 2^47) by (clear - G10 G12; unfold amem_rng, HIGHMEM_LO, SHB in G12; lia).
  assert (WB47 : W + 2 ^ wbits <= 2^47) by (clear - WAM; unfold amem_rng, HIGHMEM_LO, SHB in WAM; lia).
  assert (P2 : 1 <= 2 ^ wbits) by (assert (0 < 2 ^ wbits) by (apply Z.pow_pos_nonneg; lia); lia).
  assert (SST : S + 7176 <= SP - 4320 \/ SP <= S) by (clear - G13 LOS; lia).
  assert (WST : W + 2 ^ wbits <= SP - 4320 \/ SP <= W) by (clear - WAP LOS; lia).
  assert (EST : e <= SP - 4320 \/ SP <= e - copy) by (clear - EAP LOS; lia).
  pose proof (isd_sh_apartA SP lo S ltac:(clear - SB; lia) G11 G13 LOS LO0) as SHA.
  assert (SHS : 2147450880 <= shadow_of (SP - 4288) /\ shadow_of (SP - 192) <= 17594333495296
                /\ shadow_of (SP - 4288) + 512 = shadow_of (SP - 192)).
  { clear - LOS LOH G2 G3. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  assert (SSS : 2147450880 <= shadow_of S /\ shadow_of S + 897 <= 17594333495296).
  { clear - SB G11. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  assert (SZP56 : shz0 psegs m (pv + 56) 32)
    by (eapply (ShadowKitA.shz0_sub psegs m pv 112); [clear - PVB; lia| lia| lia| lia| clear - PVB; lia| exact SZP]).
  assert (SZS56 : shz0 psegs m (S + 68) 28)
    by (eapply (ShadowKitA.shz0_sub psegs m S 7176); [clear - SB; lia| lia| lia| lia| clear - SB; lia| exact SZS]).
  hideR G7. hideR G8. hideR G12. hideR G13. hideR G15. hideR WS. hideR WAM. hideR WAP. hideR WSA. hideR WDA.
  hideR EAP. hideR CPF. hideR SHA. hideR SST. hideR WST. hideR EST. hideR UG. hideR UF. hideR G4.
  (* updatewindow's entry: the window is set, to A_UW_WIN *)
  eapply A_updwinFW.auwA_enterW_ok; [exact UG| exact UF| exact ST| exact MI| exact RT| exact PS| exact SC| exact SZP56
                                   | exact SZS56| lia| lia| lia|].
  intros m1 junk1 a0 a2 a3 MU1 WM1 MI1 RT1 ST1 UFR1 PS1 SC1 SZP1 SZS1.
  assert (FR1 : rw_cells psegs m1 (SP - 80) [CB 8 junk; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| djR; split; [lia| exact I]]).
  assert (HC1 : rw_cells psegs m1 S (isd_cellsA pv mode last wrap hd fl dm ck rqw ipad))
    by (eapply rw_cells_transport; [exact HC| exact MU1| exact WM1| unfold isd_cellsA; djR; split; [unhideR SST; lia| exact I]]).
  assert (WC1 : rw_cells psegs m1 W [CB (Z.to_nat (2 ^ wbits)) bs])
    by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| cbn [disjoint_from cells_size csize];
                                    rewrite Nat.add_0_r, Z2Nat.id by lia; split; [unhideR WST; lia| exact I]]).
  assert (BY1 : bytes_at psegs m1 (e - copy) dcb)
    by (eapply bytes_at_transport; [exact BYC| exact MU1| djR; split; [rewrite LC; unhideR EST; lia| exact I]]).
  assert (SZS1' : shz0 psegs m1 S 7176).
  { unfold shz0 in *. eapply bytes_at_transport; [exact SZS| exact MU1|]. rewrite repeat_length.
    rewrite (A_updwinF.nshz_al S 7176) by (clear - SB G11; Z.div_mod_to_equations; lia).
    change (Z.of_nat (Z.to_nat (7176 / 8))) with 897. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (SZW1 : stk_shz0 psegs m1 (SP - 80 - 112) AM_STK).
  { unfold stk_shz0, shz0 in *. replace (SP - 80 - 112 - AM_STK) with (SP - 192 - AM_STK) by lia.
    eapply bytes_at_transport; [exact SZW| exact MU1|]. rewrite repeat_length. cbn [disjoint_from].
    assert (E : Z.of_nat (nshz (SP - 192 - AM_STK) AM_STK) = 512).
    { clear - G2. unfold nshz, AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia. }
    rewrite E. split; [| exact I].
    assert (E2 : shadow_of (SP - 192 - AM_STK) = shadow_of (SP - 4288))
      by (f_equal; unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia).
    rewrite E2. lia. }
  (* the shadow facts at m1: the frame push wrote below sp only *)
  assert (SHK1 : forall a, 0 <= a < 2^47 -> m1 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))).
  { intros a Ha. pose proof (A_pureA.shadow_belowP a Ha) as SB'. unfold HIGHMEM_LO in SB'.
    apply (A_pureA.munch_atP _ m m1 _ MU1); [lia| cbn [outside]; split; [lia| exact I]]. }
  assert (SZ0W1 : shz0 psegs m1 W (2 ^ wbits)) by (eapply shz0_keep_allR; [lia| lia| lia| exact SZ0W| exact SHK1]).
  assert (AWW1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m1 W (2 ^ wbits))
    by exact (asan_win_wmonoR _ _ _ _ AWW WM1).
  assert (CPF1 : 0 < copy ->
            amem_rng (e - copy) copy /\ (e <= SP - 80 - 112 - AM_STK \/ SP - 80 <= e - copy)
            /\ (e <= S + 68 \/ S + 96 <= e - copy)
            /\ shz psegs m1 (e - copy) copy /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m1 (e - copy) copy
            /\ rng RNG (e - copy) copy /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (e - copy) copy).
  { intros Cp. unhideR CPF. destruct (CPF Cp) as (A1 & A2 & A3 & A4 & A5).
    split; [exact A1|]. split; [unhideR EST; unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia|].
    split; [clear - A2; lia|].
    split; [eapply shz_keep_allR; [lia| lia| clear - A1 Cp; unfold amem_rng, HIGHMEM_LO, SHB in A1; lia| exact A3
                                  | exact SHK1]|].
    split; [exact (asan_win_wmonoR _ _ _ _ A4 WM1)|]. split; [exact RCP| exact A5]. }
  (* the copy into the window, back at inflateSetDictionary's ra with a0 = 0 *)
  eapply evtF_cut.
  { eapply (A_uwFromWinF.auwA_from_win_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok RNG F fc
              (SP - 80) lo pv S (fun ms => evtF psegs RNG Q ms) m1 e copy wbits wsize whave wnext W bs dcb junk1);
      [ exact UG| exact UF| exact ST1| exact MI1| exact RT1| exact SZW1| exact UFR1| exact SC1| exact SZS1| exact WC1
      | exact BY1| exact LC| exact WB| exact WS| exact WH| exact WN| exact CP| exact CE| exact EB| exact ENZ| exact W0| exact WI
      | exact WAM| unhideR WST; unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia
      | unhideR WSA; lia| exact WDA| exact SZ0W1| exact AWW1| exact RW| exact WSRW
      | unhideR EST; unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia
      | exact RCP| exact CPF1| ].
    intros m2 t0 t1 t2 a1 a2' a3' a4 a5 a6 a7 t3 t4 t5 t6 wh' wn' bs' UO MU2 WM2 MI2 RT2 ST2 SZW2 SC2 WC2.
    cbv beta.
    replace (SP - 80 - 112 - AM_STK) with (SP - 4288) in MU2
      by (unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia).
    replace (SP - 80 - 112) with (SP - 192) in MU2, SZW2 by lia.
    assert (FR2 : rw_cells psegs m2 (SP - 80) [CB 8 junk; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2|]. djR.
      split; [lia|]. split; [lia|]. split; [unhideR SST; lia|]. split; [unhideR WST; lia| exact I]. }
    assert (HC2 : rw_cells psegs m2 S (isd_cellsA pv mode last wrap hd fl dm ck rqw ipad)).
    { eapply rw_cells_transport; [exact HC1| exact MU2| exact WM2|]. unfold isd_cellsA. djR.
      split; [unhideR SST; lia|]. split; [unhideR G12; unfold amem_rng, HIGHMEM_LO, SHB in G12; lia|]. split; [lia|].
      split; [unhideR WSA; lia| exact I]. }
    assert (SZS2 : shz0 psegs m2 S 7176).
    { unfold shz0 in *. eapply bytes_at_transport; [exact SZS1'| exact MU2|]. rewrite repeat_length.
      rewrite (A_updwinF.nshz_al S 7176) by (clear - SB G11; Z.div_mod_to_equations; lia).
      change (Z.of_nat (Z.to_nat (7176 / 8))) with 897. cbn [disjoint_from].
      split; [lia|]. split; [unhideR SHA; lia|].
      split; [unhideR G12; unfold amem_rng, HIGHMEM_LO, SHB in G12; lia|].
      split; [unhideR WAM; unfold amem_rng, HIGHMEM_LO, SHB in WAM; lia| exact I]. }
    eapply isdA_uw_ok; [exact (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj G7 (conj G8 (conj G9 (conj G10
                                (conj G11 (conj G12 (conj G13 (conj G14 (conj G15 G16)))))))))))))))| exact FP| | ].
    { unfold isdA_tpre. split; [exact ST2|]. split; [exact MI2|]. split; [unfold isdA_frame; exact FR2|].
      split; [exact HC2|]. split; [exact SZS2|]. exact (conj MR (conj WR (conj LR (conj HR (conj FLR (conj DMR CKR)))))). }
    intros m3 a1'' a2'' MU3 WM3 MI3 ST3 HC3 SZS3.
    apply (K m3 t0 t1 t2 a1'' a2'' a3' a4 a5 a6 a7 t3 t4 t5 t6 wh' wn' bs' UO).
    - eapply (munch3R _ _ _ _ m m1 m2 m3); [| exact MU1| exact MU2| exact MU3].
      intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
      split; [split; [lia| exact I]|]. split; [split; [lia|]; split; [exact H2|]; split; [exact H4|]; split; [exact H5| exact I]|].
      split; [exact H3| exact I].
    - eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]].
    - exact MI3.
    - eapply A_hclearA.rt_cellsA_munch; [exact RT2| exact MU3| exact WM3|]. intros ? ?. cbn [outside].
      split; [lia| exact I].
    - exact ST3.
    - unfold stk_shz0, shz0 in *. eapply bytes_at_transport; [exact SZW2| exact MU3|]. rewrite repeat_length.
      cbn [disjoint_from]. split; [| exact I].
      assert (E : Z.of_nat (nshz (SP - 192 - AM_STK) AM_STK) = 512).
      { clear - G2. unfold nshz, AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
        Z.div_mod_to_equations. lia. }
      rewrite E.
      assert (E2 : shadow_of (SP - 192 - AM_STK) = shadow_of (SP - 4288))
        by (f_equal; unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia).
      rewrite E2. unhideR G12. unfold amem_rng, HIGHMEM_LO, SHB in G12. lia.
    - exact HC3.
    - exact SZS3.
    - destruct SC2 as (SC2a & SC2b). split.
      + eapply rw_cells_transport; [exact SC2a| exact MU3| exact WM3| unfold uw_cells; djR; split; [lia| exact I]].
      + eapply rw_cells_transport; [exact SC2b| exact MU3| exact WM3| djR; split; [lia| exact I]].
    - eapply rw_cells_transport; [exact WC2| exact MU3| exact WM3| cbn [disjoint_from cells_size csize];
                                  rewrite Nat.add_0_r, Z2Nat.id by lia; split; [unhideR WSA; lia| exact I]]. }
  intros ms' H. exact H.
Qed.

(** from inflateSetDictionary + 0x130, the checks passed (wrap = 0 or mode = DICT, and at DICT the ids equal): to updatewindow's entry, by
    isdA_body_raw or isdA_body_dict (U's H_isdRunU.isd_to_uw) *)
Lemma isd_to_uwA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (SP lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (junk : list byte) (dp : Z) (dc : list Z) (mode last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y8 y9 y14 y15 y16 y17 y18
       y21 y22 y23 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_geo SP lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_fp RNG SP pv S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_bpre m lo SP pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 mode last wrap hd fl dm ck rqw ipad ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (SP - lo) ->
  1 <= dp -> Z.of_nat (length dc) < 2 ^ 31 -> dp + Z.of_nat (length dc) <= 2 ^ 47 ->
  (dp + Z.of_nat (length dc) <= lo \/ SP <= dp) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAShadow.ck_buf RNG m dp dc ->
  (wrap = 0 \/ mode = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.ISD_DICT) -> (mode = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.ISD_DICT -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.adler32_z_model 1 dc = ck) ->
  (forall (m' : mem) (z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SP - 256, SP - 80)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (SP - 80) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_frame SP m' junk x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isd_cellsA pv mode last wrap hd fl dm ck rqw ipad) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S 7176 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.A_ISD_RA_UW) (wz (SP - 80)) x3 x4 z5 z6 z7 (wz (S + 8)) z9 (wz pv) (wz (dp + Z.of_nat (length dc)))
                (wz (Z.of_nat (length dc))) z13 z14 z15 z16 z17 z18 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz S) (wz (Z.shiftr (S + 8) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) z22 z23
                x24 x25 x26 x27 z28 z29 z30 z31)
           F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.A_UW) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP - 80)) x3 x4 x5 x6 x7 y8 y9 (wz (-2)) (wz dp) (wz (Z.of_nat (length dc))) (wz pv)
             y14 y15 y16 y17 y18 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz S) y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.A_ISD_BODY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc SP lo pv S Q m junk dp dc mode last wrap hd fl dm ck rqw ipad
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y8 y9 y14 y15 y16 y17 y18
    y21 y22 y23 GEO FP BP LOK RSL DP1 LNR DPH DPA CB WD CKE K.
  destruct (Z.eq_dec mode ISD_DICT) as [MD|MND].
  - eapply (isdA_body_dict RNG F fc SP lo pv S Q m junk dp dc mode);
      [exact GEO| exact FP| exact BP| exact LOK| exact RSL| exact DP1| exact LNR| exact DPH| exact DPA| exact CB| exact MD
      | intros NE; exfalso; exact (NE (CKE MD))| ].
    intros _ m' t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 MU WM MI RT ST FR HC SZS _.
    exact (K m' t0 t1 t2 (wz (Z.of_nat (length dc))) (wz pv) a4 a5 a6 a7 (wz (Z.of_nat (length dc))) (wz pv) (wz dp)
             t3 t4 t5 t6 MU WM MI RT ST FR HC SZS).
  - assert (W0 : wrap = 0) by (destruct WD as [W0|W0]; [exact W0| contradiction]).
    pose proof BP as (ST & MI & RT & FR & HC & SZS & _).
    pose proof GEO as (G1 & _).
    eapply (isdA_body_raw RNG F fc SP lo pv S Q m junk dp (Z.of_nat (length dc)) mode last wrap hd fl dm ck rqw ipad);
      [exact GEO| exact FP| exact BP| lia| lia| lia| exact W0| exact MND|].
    intros z14 z15 z16 z17.
    exact (K m x5 x6 x7 y9 (wz pv) z14 z15 z16 z17 y18 y22 y23 x28 x29 x30 x31 (munch_refl _ m) (wmono_refl psegs m)
             MI RT ST FR HC SZS).
Qed.

End Tail.
