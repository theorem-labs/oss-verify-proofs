(* reloc14 1a0b89b480f3a4e8a861c1a0303db828 *)
(* pc-inflate (Part D B-lib,           ): zi_getdict, ZiStmtDU r4's inflateGetDictionary_stmtU on the concrete
   srep_inf (ZiRepU r3), on the graded UBSan build. The call copies the window's live bytes [wnext, whave) and then
   [0, wnext) to the dictionary with two memcpy calls, and stores whave to *dictLength. The window's bytes come from
   srep_inf's byte cells through the SEQ twin, which keeps the window below whave.
   E1 respec (         ,           ): WDW's wbits is now 0..23, so [whave <= 32768] no longer follows from WDW. It is
   the INTERIM named Section hypothesis GD_WHAVE32 here. It is false under zlib 1.3.1 / patch 15 / 15u: a bad zlib
   header (CINFO 8..15) with windowBits 0 leaves wbits 16..23, and inflateGetDictionary then writes past the 32 KiB
   buffer (                      / 2149). Re-point once the fix is chosen: under 15uc or a HEAD fix from a window
   bound in srep_inf; under a dsl guard as a premise of the statement.
   GD_WHAVE32 closed (the fix is set-16's header check + 15u):
   [whave <= 32768] is now inflateGetDictionary_stmtU's last premise, which the getdict arm takes from the inflate
   carrier (InflateCarrier.car_whave). The Section hypothesis is gone. *)
(*           decmapU: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiEndWalkU ZiEndWalkUProof ZiLawsU ZiUpdU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem ZiApiU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ** the model's window slices *)
Lemma arr_slice_nat_length : forall (a : arr) ofs n, length (arr_slice_nat a ofs n) = n.
Proof. intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs; cbn [arr_slice_nat length]; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma arr_slice_nat_nth_error : forall (a : arr) ofs n i, (i < n)%nat ->
  nth_error (arr_slice_nat a ofs n) i = Some (arr_get a (ofs + Z.of_nat i)).
Proof.
  intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs i Hi; [lia|].
  destruct i as [|i]; cbn [arr_slice_nat nth_error].
  - rewrite Z.add_0_r. reflexivity.
  - rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Lemma arr_slice_nat_ext : forall (a b : arr) ofs n, (forall i, ofs <= i < ofs + Z.of_nat n -> arr_get a i = arr_get b i) ->
  arr_slice_nat a ofs n = arr_slice_nat b ofs n.
Proof.
  intros a b ofs n. revert ofs. induction n as [|n IH]; intros ofs H; cbn [arr_slice_nat]; [reflexivity|].
  rewrite (H ofs) by lia. rewrite (IH (ofs + 1)); [reflexivity|]. intros i Hi. apply H. lia.
Qed.

Lemma arr_slice_nat_bytes : forall (a : arr) ofs n, (forall i, ofs <= i < ofs + Z.of_nat n -> 0 <= arr_get a i < 256) ->
  Forall (fun b => 0 <= b < 256) (arr_slice_nat a ofs n).
Proof.
  intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs H; cbn [arr_slice_nat]; constructor.
  - apply H. lia.
  - apply IH. intros i Hi. apply H. lia.
Qed.

(** ** the window's byte cells read as bytes *)
Lemma cells1_bytes_at : forall (m : mem) A n (w : arr) k l,
  MemRel.cells psegs m A 1 1 n (arr_get w) -> 0 <= A -> A + n <= 2^64 -> 0 <= k -> 0 <= l -> k + l <= n ->
  bytes_at psegs m (A + k) (to_bytes (arr_slice w k l)).
Proof.
  intros m A n w k l C A0 A1 K0 L0 KL. unfold to_bytes, arr_slice.
  split; [lia|]. rewrite length_map, arr_slice_nat_length. split; [lia|].
  intros i Hi.
  rewrite nth_error_map, arr_slice_nat_nth_error by exact Hi. cbn [option_map].
  pose proof (C (k + Z.of_nat i) ltac:(lia)) as Ci. apply (CellBridge.cell_ov psegs) in Ci.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes 1 (arr_get w (k + Z.of_nat i))) (A + 1 * (k + Z.of_nat i))
                ltac:(lia) ltac:(cbn; lia) Ci) as (_ & _ & B).
  specialize (B 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in B.
  replace (A + 1 * (k + Z.of_nat i)) with (A + k + Z.of_nat i) in B by lia.
  rewrite B. reflexivity.
Qed.

(** ** the window counters under WDW (the model's state): wnext <= whave, and a live window when whave > 0 *)
Lemma wdw_win : forall s, InflateIeq.WDW s ->
  0 <= is_wnext s <= is_whave s
  /\ (is_whave s <> 0 -> is_window_blk s <> None /\ is_whave s <= arr_len (is_window s)).
Proof.
  intros s (WB & _ & WH & WN & WE & WK).
  destruct (is_window_blk s) as [b|] eqn:EB.
  - destruct WK as (WL & WS).
    assert (WNH : is_wnext s <= is_whave s).
    { destruct (Z.eq_dec (is_wsize s) 0) as [Z0|Z0]; [lia|].
      destruct (Z_lt_le_dec (is_whave s) (is_wsize s)) as [Q|Q]; [specialize (WE Z0 Q); lia| lia]. }
    split; [lia|]. intros _. split; [discriminate| lia].
  - destruct WK as (WS & WL). split; [lia|]. intros H. lia.
Qed.

(** ** the length register: [subw ; slli 32 ; srli 32] on a small difference *)
Lemma zext_sub32 : forall x, 0 <= x < 2^31 ->
  Z.land (Z.land (bv_swrap 32 x) 18446744073709551615) 4294967295 = x.
Proof.
  intros x H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2^32 `div` 2) with (2^31).
  replace ((x + 2^31) mod 2^32 - 2^31) with x by (rewrite Z.mod_small by lia; lia).
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
  rewrite !Z.land_ones by lia. rewrite !Z.mod_small by lia. reflexivity.
Qed.

Lemma land3_mod4 : forall a, 0 <= a -> a mod 4 = 0 -> Z.land a 3 = 0.
Proof. intros a Ha Hm. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2^2) with 4. exact Hm. Qed.

(** ** [not]: the complement of a 64-bit value *)
Lemma lxor_ones64 : forall x, 0 <= x < 2^64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64).
  assert (E : Z.lxor x (Z.ones 64) = Z.land (Z.lnot x) (Z.ones 64)).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases i 64) as [Lt|Ge].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit x i); reflexivity.
    - rewrite Z.ones_spec_high by lia. rewrite <- (Z.mod_small x (2^64)) by lia. rewrite Z.mod_pow2_bits_high by lia.
      reflexivity. }
  rewrite E, Z.land_ones by lia. rewrite Z.lnot_eq_pred_opp. change (Z.ones 64) with 18446744073709551615.
  Z.div_mod_to_equations. lia.
Qed.

(** ** a byte cell is its first k bytes and the rest (HookUProof's, at top level) *)
Lemma rw_cells_split_CB : forall (m : mem) A n k bs, (k <= n)%nat ->
  rw_cells psegs m A [CB n bs] ->
  rw_cells psegs m A [CB k (firstn k bs)] /\ rw_cells psegs m (A + Z.of_nat k) [CB (n - k) (skipn k bs)].
Proof.
  intros m A n k bs Hk H.
  assert (L : length bs = n) by (destruct H as [[[W _] _] _]; exact W).
  assert (R : rw_cells psegs m A ([CB k (firstn k bs)] ++ [CB (n - k) (skipn k bs)])).
  { eapply rw_cells_recast; [exact H| | |].
    - cbn. split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia| exact I].
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (Startup_kit.rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. rewrite Nat.add_0_r in R2. exact R2.
Qed.

(** ** two intervals apart, from a pointwise exclusion *)
Lemma apart_of_pointwise : forall (P : Z -> Prop) A n B k, 0 < n -> 0 < k ->
  (forall a, A <= a < A + n -> P a) -> (forall a, P a -> ~ (B <= a < B + k)) -> A + n <= B \/ B + k <= A.
Proof.
  intros P A n B k N0 K0 H1 H2.
  destruct (Z_le_gt_dec (A + n) B) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (B + k) A) as [L'|L']; [right; exact L'|].
  exfalso. apply (H2 (Z.max A B)); [apply H1; lia| lia].
Qed.

(** hide a hypothesis from the stepper (it drops the cell lists it cannot prove a store misses) *)
Ltac hide_h H := let T := type of H in change (hide T) in H.

(** carry a cell list across a munch that misses it (by lia) *)
Ltac tr_cells H MU WM :=
  lazymatch type of H with
  | rw_cells ?segs _ ?A ?cs =>
      lazymatch type of MU with
      | munch _ _ ?m' =>
          let H' := fresh "Htr" in
          assert (H' : rw_cells segs m' A cs)
            by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]);
          clear H; rename H' into H
      end
  end.

(** tr_cells with a context cut K before its lia (speed,     ) *)
Ltac tr_cells_k H MU WM K :=
  lazymatch type of H with
  | rw_cells ?segs _ ?A ?cs =>
      lazymatch type of MU with
      | munch _ _ ?m' =>
          let H' := fresh "Htr" in
          assert (H' : rw_cells segs m' A cs)
            by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; K; lia]);
          clear H; rename H' into H
      end
  end.

Section GetDictU.
  Context {rc : runConstT}.

  (** memcpy_spec with Z arguments, a possibly empty length, and the post handed to a continuation *)
  Lemma memcpy_Zn : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (D Sr n : Z) (src junk : list byte),
    0 <= D < 2^64 -> D + n <= 2^64 -> 0 <= Sr < 2^64 -> Sr + n <= 2^64 -> 0 <= n < 2^64 ->
    bytes_at psegs m Sr src -> length src = Z.to_nat n -> rw_cells psegs m D [CB (Z.to_nat n) junk] ->
    (Sr + n <= D \/ D + n <= Sr) -> mem_inv psegs m ->
    (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' D [CB (Z.to_nat n) src] -> bytes_at psegs m' Sr src ->
       evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
  Proof.
    intros until junk. intros D0 DH S0 SH N0 SRC LEN DST SEP MI K.
    eapply evt_cut.
    { eapply F_memcpy.memcpy_spec with (src := src) (junk := junk);
        rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
    cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC & SB).
    subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) in * by lia.
    eapply K; eassumption.
  Qed.

  (** the window-live branch of inflateGetDictionary (whave <> 0: the two memcpy calls), cut out of getdict_U so each
      Qed stays under the     sentence gate (     split). The statement is the branch's goal and context. *)
  Lemma getdict_U_live : forall (st : PState)
      (LB : list block)
      (L : N -> option block)
      (HA : Z -> option Z)
      (m : mem)
      (F : bvmap 5 word)
      (fc : bv 32)
      (errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv dict dlp : Z)
      (z : zstrm)
      (ist : inflate_state)
      (junk : list byte)
      (jl : word)
      (SR : ZiRepU.srep_inf m L HA pv z ist)
      (HP : RHEAP st LB m)
      (AUX : rauxv_ok m ab)
      (m1 : mem)
      (MI : mem_inv psegs m1)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (PVz : 0 < pv)
      (PV8z : pv mod 8 = 0)
      (PVR : hide (rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE'))
      (IBL : forall (b : N) (blk : block), In b (inf_blks ist) -> L b = Some blk -> In blk LB)
      (DC : rw_cells psegs m1 dict [CB (Z.to_nat 32768) junk])
      (D0 : 0 < dict)
      (DIMG : hide (dict + 32768 <= RERRNO \/ RERRNO + 4 <= dict))
      (DIMA : hide (dict + 32768 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dict))
      (DLO : dict + 32768 <= lo)
      (DLC : rw_cells psegs m1 dlp [C4 jl])
      (DL4 : dlp mod 4 = 0)
      (DLAB : dlp + 4 <= ab)
      (SPDL : bv_unsigned sp <= dlp)
      (DLD : hide (dlp + 4 <= dict \/ dict + 32768 <= dlp))
      (DPV : hide (dict + 32768 <= pv \/ pv + ZSTRM_SIZE' <= dict))
      (DLPV : hide (dlp + 4 <= pv \/ pv + ZSTRM_SIZE' <= dlp))
      (DFP : forall a : Z, fp_blks L (inf_blks ist) a -> ~ dict <= a < dict + 32768)
      (st' : inflate_state)
      (WH32 : is_whave st' <= 32768)
      (SR0 : ZiRepU.srep_inf m L HA pv z ist)
      (S W h : Z)
      (SQ : InflateIeq.SEQ ist st')
      (SAt : ZiRepU.srep_inf_at m L HA pv z st' S W h)
      (WRS : wr_at psegs m1 S 7176)
      (S8 : S mod 8 = 0)
      (SLO : 0 < S /\ (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S))
      (SHI : S + 7176 <= 2 ^ 47)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVH : pv + 2 ^ 8 <= 2 ^ 64)
      (MR : 16180 <= is_mode ist <= 16211)
      (ERRh : hide (rw_cells psegs m RERRNO [C4 errv]))
      (EMD : is_mode st' = is_mode ist)
      (ESB : is_self_blk st' = is_self_blk ist)
      (EWB : is_window_blk st' = is_window_blk ist)
      (GS : ZRepU.grant_at_hz HookU.HOOK_HDR L (is_self_blk ist) S ZiRepU.IS_SIZE)
      (GW : ZRepU.ogrant_at_hz HookU.HOOK_HDR L (is_window_blk ist) W (arr_len (is_window st')))
      (sb : block)
      (SBin : In sb LB)
      (SB0 : blk_addr sb <= S)
      (SB1 : S + 7176 <= blk_addr sb + blk_size sb)
      (SBR0 : 0 < blk_addr sb)
      (SBR1 : blk_addr sb mod 16 = 0)
      (SBR2 : 0 <= blk_size sb)
      (SBR3 : blk_addr sb + blk_size sb <= ATOP)
      (SBR4 : hide (blk_addr sb + blk_size sb <= AddrU.img_lo \/ AddrU.img_hi <= blk_addr sb))
      (WBR : W <> 0 -> W + arr_len (is_window st') <= ATOP /\ 0 < W)
      (PVB : hide (bv_unsigned sp <= pv \/ pv + 112 <= ATOP))
      (E : InflateIeq.icoreq st' = InflateIeq.icoreq ist)
      (ALW : arr_len (is_window st') = arr_len (is_window ist))
      (WIN : forall i : Z, 0 <= i < is_whave ist -> arr_get (is_window st') i = arr_get (is_window ist) i)
      (WDWi : InflateIeq.WDW ist)
      (EWH : is_whave st' = is_whave ist)
      (EWN : is_wnext st' = is_wnext ist)
      (WNH : 0 <= is_wnext st' <= is_whave st')
      (WLIVE' : is_whave st' <> 0 -> W <> 0 /\ is_whave st' <= arr_len (is_window st'))
      (SC : IS6.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h))
      (MUF : munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1)
      (WMF : wmono psegs m m1)
      (ST : stk psegs m1 lo (bv_unsigned sp + -32))
      (junk0 : list byte)
      (FR : rw_cells psegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ZST : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S)])
      (ZZA : rw_cells psegs m1 (pv + 64) [C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook)])
      (ZZF : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook)])
      (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv)])
      (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))])
      (CWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 (is_whave st'))])
      (CWN : rw_cells psegs m1 (S + 80) [C4 (Z_to_bv 64 (is_wnext st'))])
      (CWP : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
      (H0 : is_whave st' <> 0),
    evt psegs
      (fun ms' => let '(rcv, dd) := InflateApi2.inflateGetDictionary_m ist in
         exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    F (ret_pc ra) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ -2^31 <= rcv < 2^31 /\ Forall (fun b => 0 <= b < 256) dd /\ zlength dd <= 32768
           /\ munch [(dict, dict + 32768); (dlp, dlp + 4); (lo, bv_unsigned sp)] m m' /\ wmono psegs m m'
           /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
           /\ rw_cells psegs m' dict [CB (Z.to_nat 32768) (to_bytes dd ++ skipn (length dd) junk)]
           /\ rw_cells psegs m' dlp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength dd) else jl)]
           /\ ZiRepU.srep_inf m' L HA pv z ist)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1 (Z_to_bv 64 (is_whave st'))
               (Z_to_bv 64 dict) (Z_to_bv 64 dlp) (Z_to_bv 64 (is_mode ist - 16180)) (Z_to_bv 64 32) a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (if bv_eqb (Z_to_bv 64 (is_whave st')) (Z_to_bv 64 0)
             then Z_to_bv 64 (symaddr ((AddrU.f_inflateGetDictionary + 0xf4)%Z))
             else Z_to_bv 64 (symaddr ((AddrU.f_inflateGetDictionary + 0x8c)%Z)))
          fc None m1 (seg_rom psegs)).
  Proof.
    intros st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl SR HP AUX m1 MI ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z PVR IBL DC D0 DIMG DIMA DLO DLC DL4 DLAB SPDL DLD DPV DLPV DFP st' WH32 SR0 S W h SQ SAt WRS S8 SLO SHI PV0 PV8 PVH MR ERRh EMD ESB EWB GS GW sb SBin SB0 SB1 SBR0 SBR1 SBR2 SBR3 SBR4 WBR PVB E ALW WIN WDWi EWH EWN WNH WLIVE' SC MUF WMF ST junk0 FR ZST ZZA ZZF ISTRM IMODE CWH CWN CWP H0.
    pose proof (@ATOP_lo rc) as AL.
    br_f_by B9 ltac:(land_ones_lia B9).
    destruct (WLIVE' H0) as (WNZ & WHL). destruct (WBR WNZ) as (WB1 & WB2).
    (* speed (    ): drop the implications / hide the <> fact lia would split on; WB2 gives 0 < W *)
    clear WBR WLIVE'. assert (H0p : 0 < is_whave st') by (clear - H0 WNH; lia). hide_h H0.
    (* mv s1,a2 ; lwu a2 = wnext ; ld a4 = window ; add a3 ; bltu a3,a4 (trap) *)
    zstep. zstep. rewrite (zx32_small (is_wnext st')) by lia. zstep. zstep. zstep. bf B10.
    (* snez ; seqz ; xor ; beqz (trap) *)
    zstep. zstep. zstep.
    rewrite (proj2 (Z.ltb_lt 0 W)) by lia. rewrite (proj2 (Z.ltb_ge (is_wnext st' + W) 1)) by lia. cbn [Z.b2z Z.lxor].
    zstep. bf B11. try clear B9. try clear B10. try clear B11.
    (* subw ; slli 32 ; srli 32 ; mv a0 ; mv s2 ; mv a1 ; jal memcpy *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (zext_sub32 (is_whave st' - is_wnext st')) by lia.
    (* memcpy(dict, window + wnext, whave - wnext) *)
    assert (WC1 : MemRel.cells psegs m1 W 1 1 (arr_len (is_window st')) (arr_get (is_window st'))).
    { pose proof SAt as (_ & _ & _ & _ & WCm & _). unfold Segs6u.s6u_segs in WCm.
      eapply ZdLawsU.cells_agree_in with (lo := W) (len := arr_len (is_window st'));
        [exact (WCm WNZ)| intros x Hx; apply MUF; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]| lia| lia| lia| lia|].
      right. cbn. lia. }
    destruct (rw_cells_split_CB m1 dict (Z.to_nat 32768) (Z.to_nat (is_whave st' - is_wnext st')) junk ltac:(lia) DC) as (DC1 & DC2).
    assert (LJ : length junk = Z.to_nat 32768) by (destruct DC as [[[LJ _] _] _]; exact LJ). clear DC. hide_h LJ.
    (* the window lies apart from the dictionary (both inside different blocks of the stream's footprint) *)
    assert (WSEP : W + arr_len (is_window st') <= dict \/ dict + 32768 <= W).
    { unfold ZRepU.ogrant_at, ZRepU.ogrant_at_hz in GW. destruct (is_window_blk ist) as [b|] eqn:EBk; [| exfalso; exact (WNZ GW)].
      eapply (apart_of_pointwise (fp_blks L (LibInvD.inf_blks ist))); [lia| lia| | exact DFP].
      intros a Ha. apply (ZdLawsU.grant_in L b W (arr_len (is_window st')) a); [exact GW| exact (ZiLawsU.in_inf_win ist b EBk)| exact Ha]. }
    assert (SSEP : S + 7176 <= dict \/ dict + 32768 <= S).
    { eapply (apart_of_pointwise (fp_blks L (LibInvD.inf_blks ist))); [lia| lia| | exact DFP].
      intros a Ha. apply (ZdLawsU.grant_in L (is_self_blk ist) S ZiRepU.IS_SIZE a);
        [exact GS| apply ZiLawsU.in_inf_self| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; exact Ha]. }
    clear WNZ.
    pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
    eapply (memcpy_Zn _ m1) with (D := dict) (Sr := is_wnext st' + W) (n := is_whave st' - is_wnext st')
      (src := to_bytes (arr_slice (is_window st') (is_wnext st') (is_whave st' - is_wnext st')));
      [lia| lia| lia| lia| lia
      | replace (is_wnext st' + W) with (W + is_wnext st') by lia;
        apply (cells1_bytes_at m1 W (arr_len (is_window st'))); [exact WC1| lia| lia| lia| lia| lia]
      | unfold to_bytes, arr_slice; rewrite length_map, arr_slice_nat_length; reflexivity
      | exact DC1| lia| exact MI|].
    intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m2 MU2 WM2 MI2 DCn SB2.
    replace (ret_pc (Z_to_bv 64 (symaddr ((AddrU.f_inflateGetDictionary + 0xcc)%Z)))) with (Z_to_bv 64 (symaddr ((AddrU.f_inflateGetDictionary + 0xcc)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    (* across the first copy: everything but dict's first bytes *)
    tr_cells CWH MU2 WM2. tr_cells CWN MU2 WM2. tr_cells CWP MU2 WM2. tr_cells FR MU2 WM2. tr_cells DLC MU2 WM2.
    tr_cells DC2 MU2 WM2.
    eapply stk_transport_disjoint in ST; [| exact MU2| exact WM2| cbn [disjoint_from]; lia].
    assert (WC2 : MemRel.cells psegs m2 W 1 1 (arr_len (is_window st')) (arr_get (is_window st'))).
    { eapply ZdLawsU.cells_agree_in with (lo := W) (len := arr_len (is_window st'));
        [exact WC1| intros x Hx; apply MU2; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]| lia| lia| lia| lia|].
      right. cbn. lia. }
    clear WC1 MI.
    (* lwu a1 = whave ; not a2,s2 ; bltu a2,a1 (trap) *)
    zstep. rewrite (zx32_small (is_whave st')) by lia. zstep. zstep.
    rewrite (lxor_ones64 dict) by lia. bf B12.
    (* lwu a2 = wnext ; add a0,s2,a1 ; bgeu a2,a0 (trap) *)
    zstep. rewrite (zx32_small (is_wnext st')) by lia. zstep. zstep. bf B13. try clear B12. try clear B13.
    (* ld a1 = window ; sub a0,a0,a2 ; jal memcpy *)
    zstep. zstep. zstep.
    (* memcpy(dict + whave - wnext, window, wnext) *)
    replace (dict + Z.of_nat (Z.to_nat (is_whave st' - is_wnext st'))) with (dict + is_whave st' + - is_wnext st') in DC2 by lia.
    assert (K2 : (Z.to_nat (is_wnext st') <= Z.to_nat 32768 - Z.to_nat (is_whave st' - is_wnext st'))%nat) by (clear - WNH WH32; lia).
    destruct (rw_cells_split_CB m2 (dict + is_whave st' + - is_wnext st') (Z.to_nat 32768 - Z.to_nat (is_whave st' - is_wnext st')) (Z.to_nat (is_wnext st')) _ K2 DC2)
      as (DC2a & DC2b).
    clear DC2 K2.
    eapply (memcpy_Zn _ m2) with (D := dict + is_whave st' + - is_wnext st') (Sr := W) (n := is_wnext st')
      (src := to_bytes (arr_slice (is_window st') 0 (is_wnext st')));
      [lia| lia| lia| lia| lia
      | rewrite <- (Z.add_0_r W) at 1; apply (cells1_bytes_at m2 W (arr_len (is_window st'))); [exact WC2| lia| lia| lia| lia| lia]
      | unfold to_bytes, arr_slice; rewrite length_map, arr_slice_nat_length; reflexivity
      | exact DC2a| lia| exact MI2|].
    intros t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d m3 MU3 WM3 MI3 DCm SB3.
    replace (ret_pc (Z_to_bv 64 (symaddr ((AddrU.f_inflateGetDictionary + 0xf0)%Z)))) with (Z_to_bv 64 (symaddr ((AddrU.f_inflateGetDictionary + 0xf0)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    tr_cells CWH MU3 WM3. tr_cells FR MU3 WM3. tr_cells DLC MU3 WM3. tr_cells DCn MU3 WM3. tr_cells_k DC2b MU3 WM3 ltac:(clear - WNH WH32).
    eapply stk_transport_disjoint in ST; [| exact MU3| exact WM3| cbn [disjoint_from]; lia].
    clear MI2 WC2 CWN CWP WSEP SSEP.
    (* mv a2,s1 ; beqz a2 ; andi a0,a2,3 ; bnez a0 (trap) ; lw a1 = whave ; sw a1,0(a2) *)
    zstep. zstep. bf B14. zstep. rewrite (land3_mod4 dlp) by lia. zstep. bf B15. try clear B14. try clear B15.
    zstep. rewrite (Stdio_pure.sx32_small (is_whave st')) by lia.
    hide_h MUF. hide_h MU2. hide_h MU3. hide_h WMF. hide_h WM2. hide_h WM3.
    pose proof (munch_refl [(dlp, dlp + 4)] m3) as MU4. pose proof (wmono_refl psegs m3) as WM4.
    zstep.
    (* the epilogue *)
    zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
    apply evt_done.
    match goal with |- context [MS _ _ _ _ None ?mm (seg_rom psegs) = _] => set (mf := mm) in * end.
    unfold hide in MUF, MU2, MU3, WMF, WM2, WM3, ERRh, LJ. clear PVR DLD SBR4.
    (* the model's answer *)
    set (n1 := is_whave st' - is_wnext st') in *.
    assert (EN1 : n1 = is_whave st' - is_wnext st') by reflexivity.
    set (dd := arr_slice (is_window ist) (is_wnext ist) (is_whave ist - is_wnext ist) ++ arr_slice (is_window ist) 0 (is_wnext ist)).
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    replace (InflateApi2.inflateGetDictionary_m ist) with (Z_OK, dd)
      by (unfold InflateApi2.inflateGetDictionary_m; rewrite CK, (proj2 (Z.eqb_neq (is_whave ist) 0) ltac:(rewrite <- EWH; exact H0)); reflexivity).
    cbv beta iota.
    (* dd is the twin's two slices *)
    assert (EDD : to_bytes dd = to_bytes (arr_slice (is_window st') (is_wnext st') n1) ++ to_bytes (arr_slice (is_window st') 0 (is_wnext st'))).
    { unfold dd, to_bytes, n1. rewrite map_app. rewrite <- EWH, <- EWN. unfold arr_slice. f_equal; f_equal.
      - apply arr_slice_nat_ext. intros i Hi. symmetry. apply WIN. rewrite Z2Nat.id in Hi by lia. lia.
      - apply arr_slice_nat_ext. intros i Hi. symmetry. apply WIN. rewrite Z2Nat.id in Hi by lia. lia. }
    assert (LDD : length dd = Z.to_nat (is_whave st')).
    { unfold dd, arr_slice. rewrite length_app, !arr_slice_nat_length. rewrite <- EWH, <- EWN. clear - WNH. lia. }
    (* the whole write set *)
    assert (MUALL : munch [(dict, dict + 32768); (dlp, dlp + 4); (lo, bv_unsigned sp)] m mf).
    { intros x Hx. cbn [outside] in Hx.
      rewrite (MU4 x) by (cbn [outside]; split; [clear - Hx; lia| exact I]).
      rewrite (MU3 x) by (cbn [outside]; split; [clear - Hx WNH WH32; lia| exact I]).
      rewrite (MU2 x) by (cbn [outside]; split; [clear - Hx EN1 WNH WH32; lia| exact I]).
      rewrite (MUF x) by (cbn [outside]; split; [clear - Hx LOSP; lia| exact I]). reflexivity. }
    assert (WMALL : wmono psegs m mf) by (eapply wmono_trans; [exact WMF| eapply wmono_trans; [exact WM2| eapply wmono_trans; [exact WM3| exact WM4]]]).
    do 16 eexists.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; lia|].
    split.
    { unfold dd. apply Forall_app. split; apply arr_slice_nat_bytes; intros i Hi; rewrite Z2Nat.id in Hi by lia;
        rewrite <- (WIN i) by lia; pose proof SAt as (_ & _ & _ & _ & _ & RG & _); unfold ZiRepU.isk_ranges in RG;
        decompose [and] RG; match goal with H : forall i, 0 <= i < arr_len (is_window st') -> _ |- _ => apply H end; lia. }
    split; [unfold zlength; rewrite LDD; lia|].
    split; [exact MUALL|]. split; [exact WMALL|]. split; [assumption|]. split; [assumption|].
    split.
    { eapply rw_cells_transport; [exact ERRh| exact MUALL| exact WMALL| cbn [disjoint_from]; simpl_sizes; unfold hide in DIMG; unfold RERRNO in *; lia]. }
    split.
    { unfold hide in DIMA. eapply rauxv_ok_frame; [exact AUX| exact MUALL| exact WMALL|].
      unfold RAUXV_CELL in *. constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]. }
    split.
    { (* the three pieces: [wnext, whave), [0, wnext), the rest of the old bytes *)
      assert (DCALL : rw_cells psegs mf dict
                ([CB (Z.to_nat n1) (to_bytes (arr_slice (is_window st') (is_wnext st') n1))]
                 ++ [CB (Z.to_nat (is_wnext st')) (to_bytes (arr_slice (is_window st') 0 (is_wnext st')))]
                 ++ [CB (Z.to_nat 32768 - Z.to_nat n1 - Z.to_nat (is_wnext st')) (skipn (Z.to_nat (is_wnext st')) (skipn (Z.to_nat n1) junk))])).
      { apply (proj2 (Startup_kit.rw_cells_app psegs mf dict _ _)). split; [exact DCn|].
        apply (proj2 (Startup_kit.rw_cells_app psegs mf _ _ _)). cbn [cells_size csize Nat.add]. split.
        - replace (dict + Z.of_nat (Z.to_nat n1 + 0)) with (dict + is_whave st' + - is_wnext st') by (clear - EN1 WNH; lia). exact DCm.
        - cbn [cells_size csize Nat.add].
          replace (dict + Z.of_nat (Z.to_nat n1 + 0) + Z.of_nat (Z.to_nat (is_wnext st') + 0))
            with (dict + is_whave st' + - is_wnext st' + Z.of_nat (Z.to_nat (is_wnext st'))) by (clear - EN1 WNH; lia).
          exact DC2b. }
      eapply rw_cells_recast; [exact DCALL| | |].
      - cbn. split; [|exact I]. rewrite length_app, length_skipn, LDD, LJ. unfold to_bytes. rewrite length_map, LDD. clear - WNH WH32. lia.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite EDD, LDD, skipn_skipn, <- !app_assoc.
        replace (Z.to_nat (is_wnext st') + Z.to_nat n1)%nat with (Z.to_nat (is_whave st')) by (clear - EN1 WNH; lia). reflexivity.
      - cbn [cells_size csize app]. clear - EN1 WNH WH32. lia. }
    split.
    { rewrite Z.eqb_refl. cbv iota. unfold zlength. rewrite LDD, Z2Nat.id by lia. exact DLC. }
    eapply ZiLawsU.srep_inf_frame_ok; [exact SR0|].
    intros a [Ha|Ha].
    + unfold fp_strm, DslZlib.SIZEOF_z_stream in Ha. cbn in Ha.
      apply MUALL. rewrite wa_unsigned by lia. cbn [outside]. unfold hide in DPV, DLPV, PVB. change ZSTRM_SIZE' with 112 in DPV, DLPV.
      clear - Ha DPV DLPV PVB ATL. lia.
    + destruct Ha as (b & blk & Hb & Lb & Ha).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (IBL b blk Hb Lb)) as (BR0 & BR1 & BR2 & BR3 & BR4).
      apply MUALL. rewrite wa_unsigned by (clear - Ha BR0 BR3 ATL LOSP SPAB AB; lia). cbn [outside].
      pose proof (DFP a (ex_intro _ b (ex_intro _ blk (conj Hb (conj Lb Ha))))) as DA. clear - Ha BR3 ATL LOSP SPDL DA. lia.
  Qed.

  (** inflateGetDictionary *)
  Theorem getdict_U : inflateGetDictionary_stmtU ZiRepU.srep_inf.
  Proof.
    unfold inflateGetDictionary_stmtU. intros until jl. intros PRE DC D0 DIMG DIMA DLO DLC DL4 DLAB SPDL DLD DPV DLPV DFP WH32.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (srep_inf_open _ _ _ _ _ _ SR) as (st' & S & W & h & SQ & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    apply ZiEndWalkUProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkUProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR. unfold ZI_STACK_U in LOSP.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR.
    (* where the struct, the window and the z_stream lie: below ATOP, or the z_stream above sp *)
    destruct (ZiUpdU.seq_core3 ist st' SQ) as (EMD & ESB & EWB).
    pose proof SAt as (_ & _ & _ & _ & _ & _ & (GS & GW) & _). rewrite ESB in GS. rewrite EWB in GW.
    destruct (ZiUpdU.struct_blk L LB ist S GS IBL) as (sb & SBin & SB0 & SB1). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB1.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (SBR0 & SBR1 & SBR2 & SBR3 & SBR4).
    assert (WBR : W <> 0 -> W + arr_len (is_window st') <= ATOP /\ 0 < W).
    { intros WNZ. destruct (ZiUpdU.window_blk L LB ist W _ GW WNZ IBL) as (wb & WBin & WB0 & WB1).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ wb HP WBin) as (WR0 & WR1 & WR2 & WR3 & WR4).
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & WP & _)). destruct (WP WNZ) as (_ & _ & WLO & _).
      clear - WB0 WB1 WR0 WR3. lia. }
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP PVR) as PVB. change ZSTRM_SIZE' with 112 in PVB.
    (* the window counters, through the twin *)
    pose proof SQ as (E & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ALW & _ & _ & _ & WIN & WDWi & _).
    assert (EWH : is_whave st' = is_whave ist) by (unfold InflateIeq.icoreq in E; injection E; intros; assumption).
    assert (EWN : is_wnext st' = is_wnext ist) by (unfold InflateIeq.icoreq in E; injection E; intros; assumption).
    destruct (wdw_win ist WDWi) as (WNH & WLIVE).
    assert (WLIVE' : is_whave st' <> 0 -> W <> 0 /\ is_whave st' <= arr_len (is_window st')).
    { intros HZ. rewrite EWH in HZ. destruct (WLIVE HZ) as (BN & HL). split.
      - intros W0. pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & WE0 & _)).
        apply BN. rewrite <- EWB. apply (proj1 WE0). exact W0.
      - rewrite EWH, ALW. exact HL. }
    rewrite <- EWH, <- EWN in WNH. rewrite <- EWH in WH32.
    (* the struct's cells the call reads: whave, wnext, the window pointer *)
    pose proof SAt as (_ & _ & SC & _).
    pose proof (IS6.is6_whave _ _ _ _ SC) as CWH0. pose proof (IS6.is6_wnext _ _ _ _ SC) as CWN0.
    pose proof (IS6.is6_window _ _ _ _ SC) as CWP0. unfold Segs6u.s6u_segs in CWH0, CWN0, CWP0.
    cbn [is_whave is_wnext iset_head ISLayout.q_window] in CWH0, CWN0, CWP0.
    assert (CWH : rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 (is_whave st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CWH0| exact WRS| lia| lia]).
    assert (CWN : rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 (is_wnext st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CWN0| exact WRS| lia| lia]).
    assert (CWP : rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)]) by (eapply ZiUpdU.cell_rw_C8; [exact CWP0| exact WRS| lia| lia]).
    clear CWH0 CWN0 CWP0.
    (* the frame's four saves (below sp) miss them all; the stepper cannot see that, so carry them by hand *)
    clear ZOP. hide_h ZST. hide_h ZZA. hide_h ZZF. hide_h ISTRM. hide_h IMODE. hide_h CWH. hide_h CWN. hide_h CWP.
    (* lia is exponential in the disjunctions it sees: hide the ones the walk does not need *)
    hide_h PVR. hide_h DLD. hide_h DPV. hide_h DLPV. hide_h DIMG. hide_h DIMA. hide_h SBR4. clear WLIVE.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MUF. pose proof (wmono_refl psegs m) as WMF.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    unfold hide in ZST, ZZA, ZZF, ISTRM, IMODE, CWH, CWN, CWP.
    tr_cells ZST MUF WMF. tr_cells ZZA MUF WMF. tr_cells ZZF MUF WMF. tr_cells ISTRM MUF WMF. tr_cells IMODE MUF WMF.
    tr_cells CWH MUF WMF. tr_cells CWN MUF WMF. tr_cells CWP MUF WMF.
    hide_h PVB.
    zstep. zstep. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; lia); try clear B1 | idtac].
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; lia); try clear B5 | idtac].
    zstep. zstep. bt B6.
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkUProof.swrap_mode_e (is_mode ist)) by lia.
    (* bgeu a3,a4 (mode - HEAD >= 32: not taken) *)
    zstep. bf B7.
    (* beqz a1 (dict: not taken) ; lw a0 = whave ; beqz a0 *)
    zstep. bf B8.
    (* speed (    ): the branch facts so far are spent; their <> forms only multiply lia's cases *)
    try clear B0. try clear B2. try clear B3. try clear B4. try clear B6. try clear B7. try clear B8.
    zstep. rewrite (Stdio_pure.sx32_small (is_whave st')) by lia.
    zstep.
    destruct (Z.eq_dec (is_whave st') 0) as [H0|H0].
    - br_t_by B9 ltac:(land_ones_lia B9).
      (* no window bytes: beqz a2 (dlp) ; andi a0,a2,3 ; bnez a0 (trap) ; lw a1 = whave ; sw a1,0(a2) ; the epilogue *)
      zstep. bf B14. zstep. rewrite (land3_mod4 dlp) by lia. zstep. bf B15. try clear B9. try clear B14. try clear B15.
      zstep. rewrite (Stdio_pure.sx32_small (is_whave st')) by lia.
      hide_h MUF. hide_h WMF.
      pose proof (munch_refl [(dlp, dlp + 4)] m1) as MU4. pose proof (wmono_refl psegs m1) as WM4.
      zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
      apply evt_done.
      match goal with |- context [MS _ _ _ _ None ?mm (seg_rom psegs) = _] => set (mf := mm) in * end.
      unfold hide in MUF, WMF, ERRh. clear PVR DLD SBR4.
      assert (CK : Inflate.inflateStateCheck ist = false).
      { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
      replace (InflateApi2.inflateGetDictionary_m ist) with (Z_OK, @nil Z)
        by (unfold InflateApi2.inflateGetDictionary_m; rewrite CK, (proj2 (Z.eqb_eq (is_whave ist) 0) ltac:(rewrite <- EWH; exact H0));
            reflexivity).
      cbv beta iota.
      assert (MUALL : munch [(dict, dict + 32768); (dlp, dlp + 4); (lo, bv_unsigned sp)] m mf).
      { intros x Hx. cbn [outside] in Hx.
        rewrite (MU4 x) by (cbn [outside]; split; [lia| exact I]).
        rewrite (MUF x) by (cbn [outside]; split; [lia| exact I]). reflexivity. }
      assert (WMALL : wmono psegs m mf) by (eapply wmono_trans; [exact WMF| exact WM4]).
      do 16 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; lia|].
      split; [constructor|]. split; [unfold zlength; cbn [length]; lia|].
      split; [exact MUALL|]. split; [exact WMALL|]. split; [assumption|]. split; [assumption|].
      split.
      { eapply rw_cells_transport; [exact ERRh| exact MUALL| exact WMALL| cbn [disjoint_from]; simpl_sizes; unfold hide in DIMG; unfold RERRNO in *; lia]. }
      split.
      { unfold hide in DIMA. eapply rauxv_ok_frame; [exact AUX| exact MUALL| exact WMALL|].
        unfold RAUXV_CELL in *. constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]. }
      split; [cbn [to_bytes map app length skipn]; exact DC|].
      split; [rewrite Z.eqb_refl; cbv iota; rewrite H0 in DLC; exact DLC|].
      eapply ZiLawsU.srep_inf_frame_ok; [exact SR0|].
      intros a [Ha|Ha].
      + unfold fp_strm, DslZlib.SIZEOF_z_stream in Ha. cbn in Ha.
        apply MUALL. rewrite wa_unsigned by lia. cbn [outside]. unfold hide in DPV, DLPV, PVB. change ZSTRM_SIZE' with 112 in DPV, DLPV.
        clear - Ha DPV DLPV PVB ATL. lia.
      + destruct Ha as (b & blk & Hb & Lb & Ha).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (IBL b blk Hb Lb)) as (BR0 & BR1 & BR2 & BR3 & BR4).
        apply MUALL. rewrite wa_unsigned by (clear - Ha BR0 BR3 ATL LOSP SPAB AB; lia). cbn [outside].
        pose proof (DFP a (ex_intro _ b (ex_intro _ blk (conj Hb (conj Lb Ha))))) as DA. clear - Ha BR3 ATL LOSP SPDL DA. lia.
    - exact (getdict_U_live st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl SR HP AUX m1 MI ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z PVR IBL DC D0 DIMG DIMA DLO DLC DL4 DLAB SPDL DLD DPV DLPV DFP st' WH32 SR0 S W h SQ SAt WRS S8 SLO SHI PV0 PV8 PVH MR ERRh EMD ESB EWB GS GW sb SBin SB0 SB1 SBR0 SBR1 SBR2 SBR3 SBR4 WBR PVB E ALW WIN WDWi EWH EWN WNH WLIVE' SC MUF WMF ST junk0 FR ZST ZZA ZZF ISTRM IMODE CWH CWN CWP H0).
  Qed.
End GetDictU.
