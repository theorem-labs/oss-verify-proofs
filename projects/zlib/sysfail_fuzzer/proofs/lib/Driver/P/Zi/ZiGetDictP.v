(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SymPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ZRepP ZRepLawsP F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiEndWalkP ZiEndWalkPProof ZiLawsP ZiUpdP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem ZiApiP ZiApiKitP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma arr_slice_nat_lengthPg : forall (a : arr) ofs n, length (arr_slice_nat a ofs n) = n.
Proof. intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs; cbn [arr_slice_nat length]; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma arr_slice_nat_nth_errorPg : forall (a : arr) ofs n i, (i < n)%nat ->
  nth_error (arr_slice_nat a ofs n) i = Some (arr_get a (ofs + Z.of_nat i)).
Proof.
  intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs i Hi; [lia|].
  destruct i as [|i]; cbn [arr_slice_nat nth_error].
  - rewrite Z.add_0_r. reflexivity.
  - rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Lemma arr_slice_nat_extPg : forall (a b : arr) ofs n, (forall i, ofs <= i < ofs + Z.of_nat n -> arr_get a i = arr_get b i) ->
  arr_slice_nat a ofs n = arr_slice_nat b ofs n.
Proof.
  intros a b ofs n. revert ofs. induction n as [|n IH]; intros ofs H; cbn [arr_slice_nat]; [reflexivity|].
  rewrite (H ofs) by lia. rewrite (IH (ofs + 1)); [reflexivity|]. intros i Hi. apply H. lia.
Qed.

Lemma arr_slice_nat_bytesPg : forall (a : arr) ofs n, (forall i, ofs <= i < ofs + Z.of_nat n -> 0 <= arr_get a i < 256) ->
  Forall (fun b => 0 <= b < 256) (arr_slice_nat a ofs n).
Proof.
  intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs H; cbn [arr_slice_nat]; constructor.
  - apply H. lia.
  - apply IH. intros i Hi. apply H. lia.
Qed.

 
Lemma cells1_bytes_atPg : forall (m : mem) A n (w : arr) k l,
  MemRel.cells psegsS m A 1 1 n (arr_get w) -> 0 <= A -> A + n <= 2^64 -> 0 <= k -> 0 <= l -> k + l <= n ->
  bytes_at psegsS m (A + k) (to_bytes (arr_slice w k l)).
Proof.
  intros m A n w k l C A0 A1 K0 L0 KL. unfold to_bytes, arr_slice.
  split; [lia|]. rewrite length_map, arr_slice_nat_lengthPg. split; [lia|].
  intros i Hi.
  rewrite nth_error_map, arr_slice_nat_nth_errorPg by exact Hi. cbn [option_map].
  pose proof (C (k + Z.of_nat i) ltac:(lia)) as Ci. apply (CellBridge.cell_ov psegsS) in Ci.
  pose proof (CellBridge.ov_bytes_at psegsS m (Z_to_le_bytes 1 (arr_get w (k + Z.of_nat i))) (A + 1 * (k + Z.of_nat i))
                ltac:(lia) ltac:(cbn; lia) Ci) as (_ & _ & B).
  specialize (B 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in B.
  replace (A + 1 * (k + Z.of_nat i)) with (A + k + Z.of_nat i) in B by lia.
  rewrite B. reflexivity.
Qed.

 
Lemma wdw_winPg : forall s, InflateIeq.WDW s ->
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

 
Lemma zext_sub32Pg : forall x, 0 <= x < 2^31 ->
  Z.land (Z.land (bv_swrap 32 x) 18446744073709551615) 4294967295 = x.
Proof.
  intros x H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2^32 `div` 2) with (2^31).
  replace ((x + 2^31) mod 2^32 - 2^31) with x by (rewrite Z.mod_small by lia; lia).
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
  rewrite !Z.land_ones by lia. rewrite !Z.mod_small by lia. reflexivity.
Qed.

Lemma land3_mod4Pg : forall a, 0 <= a -> a mod 4 = 0 -> Z.land a 3 = 0.
Proof. intros a Ha Hm. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2^2) with 4. exact Hm. Qed.

 
Lemma lxor_ones64Pg : forall x, 0 <= x < 2^64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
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

 
Lemma rw_cells_split_CBPg : forall (m : mem) A n k bs, (k <= n)%nat ->
  rw_cells psegsS m A [CB n bs] ->
  rw_cells psegsS m A [CB k (firstn k bs)] /\ rw_cells psegsS m (A + Z.of_nat k) [CB (n - k) (skipn k bs)].
Proof.
  intros m A n k bs Hk H.
  assert (L : length bs = n) by (destruct H as [[[W _] _] _]; exact W).
  assert (R : rw_cells psegsS m A ([CB k (firstn k bs)] ++ [CB (n - k) (skipn k bs)])).
  { eapply rw_cells_recast; [exact H| | |].
    - cbn. split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia| exact I].
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (Startup_kit.rw_cells_app psegsS m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. rewrite Nat.add_0_r in R2. exact R2.
Qed.

 
Lemma apart_of_pointwisePg : forall (P : Z -> Prop) A n B k, 0 < n -> 0 < k ->
  (forall a, A <= a < A + n -> P a) -> (forall a, P a -> ~ (B <= a < B + k)) -> A + n <= B \/ B + k <= A.
Proof.
  intros P A n B k N0 K0 H1 H2.
  destruct (Z_le_gt_dec (A + n) B) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (B + k) A) as [L'|L']; [right; exact L'|].
  exfalso. apply (H2 (Z.max A B)); [apply H1; lia| lia].
Qed.



Ltac aonlyPg :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac | _ => fail end;
      lazymatch T with
      | _ <= _ => fail | _ < _ => fail | _ >= _ => fail | _ > _ => fail
      | _ <= _ < _ => fail | _ <= _ <= _ => fail | _ < _ <= _ => fail | _ < _ < _ => fail
      | @eq Z _ _ => fail | @eq nat _ _ => fail | @eq N _ _ => fail
      | ~ _ => fail | _ /\ _ => fail | _ \/ _ => fail | False => fail
      | _ => clear H
      end
  end.
Ltac lia_aPg := first [ solve [ aonlyPg; lia ] | lia ].

 
Ltac hide_hPg H := let T := type of H in change (hide T) in H.

 
Ltac tr_cellsPg H MU WM :=
  lazymatch type of H with
  | rw_cells ?segs _ ?A ?cs =>
      lazymatch type of MU with
      | munch _ _ ?m' =>
          let H' := fresh "Htr" in
          assert (H' : rw_cells segs m' A cs)
            by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia_aPg]);
          clear H; rename H' into H
      end
  end.
 
Ltac tr_cellsPg_by H MU WM tac :=
  lazymatch type of H with
  | rw_cells ?segs _ ?A ?cs =>
      lazymatch type of MU with
      | munch _ _ ?m' =>
          let H' := fresh "Htr" in
          assert (H' : rw_cells segs m' A cs)
            by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; tac]);
          clear H; rename H' into H
      end
  end.

Section GetDictP.
  Context {rc : runConstT}.

   
  Lemma memcpy_ZnPg : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (D Sr n : Z) (src junk : list byte),
    0 <= D < 2^64 -> D + n <= 2^64 -> 0 <= Sr < 2^64 -> Sr + n <= 2^64 -> 0 <= n < 2^64 ->
    bytes_at psegsS m Sr src -> length src = Z.to_nat n -> rw_cells psegsS m D [CB (Z.to_nat n) junk] ->
    (Sr + n <= D \/ D + n <= Sr) -> mem_inv psegsS m ->
    (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       munch [(D, D + n)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' D [CB (Z.to_nat n) src] -> bytes_at psegsS m' Sr src ->
       evt psegsS Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_memcpy) fc None m (seg_rom psegsS)).
  Proof using.
    intros until junk. intros D0 DH S0 SH N0 SRC LEN DST SEP MI K.
    eapply evt_cut.
    { eapply F_memcpy.memcpy_spec with (src := src) (junk := junk);
        rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
    cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC & SB).
    subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) in * by lia.
    eapply K; eassumption.
  Qed.

   
  

  Lemma getdict_post :
    forall (st : PState)
      (LB : list block)
      (L : N -> option block)
      (HA : Z -> option Z)
      (m : mem)
      (F : bvmap 5 word)
      (fc : bv 32)
      (errv : word)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (dict : Z)
      (dlp : Z)
      (z : zstrm)
      (ist : inflate_state)
      (junk : list byte)
      (jl : word)
      (SR : ZiRepP.srep_inf m L HA pv z ist)
      (HP : RHEAP st LB m)
      (AUX : rauxv_ok m ab)
      (m1 : mem)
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
      (IBL : forall (b : N) (blk : block), In b (inf_blks ist) -> L b = Some blk -> In blk LB)
      (D0 : 0 < dict)
      (DIMG : hide (dict + 32768 <= RERRNO \/ RERRNO + 4 <= dict))
      (DIMA : hide (dict + 32768 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dict))
      (DLO : dict + 32768 <= lo)
      (DL4 : dlp mod 4 = 0)
      (DLAB : dlp + 4 <= ab)
      (SPDL : bv_unsigned sp <= dlp)
      (DPV : hide (dict + 32768 <= pv \/ pv + ZSTRM_SIZE' <= dict))
      (DLPV : hide (dlp + 4 <= pv \/ pv + ZSTRM_SIZE' <= dlp))
      (DFP : forall a : Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L (inf_blks ist) a -> ~ dict <= a < dict + 32768)
      (st' : inflate_state)
      (WH32 : is_whave st' <= 32768)
      (SR0 : ZiRepP.srep_inf m L HA pv z ist)
      (S : Z)
      (W : Z)
      (h : Z)
      (SQ : InflateIeq.SEQ ist st')
      (SAt : ZiRepP.srep_inf_at m L HA pv z st' S W h)
      (WRS : wr_at psegsS m1 S 7176)
      (S8 : S mod 8 = 0)
      (SLO : 0 < S /\ (S + 7176 <= 65536 \/ AddrPS.img_hi <= S))
      (SHI : S + 7176 <= 2 ^ 47)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVH : pv + 2 ^ 8 <= 2 ^ 64)
      (MR : 16180 <= is_mode ist <= 16211)
      (AL : 140735332483072 <= ATOP)
      (ERRh : rw_cells psegsS m RERRNO [C4 errv])
      (EMD : is_mode st' = is_mode ist)
      (ESB : is_self_blk st' = is_self_blk ist)
      (EWB : is_window_blk st' = is_window_blk ist)
      (GS : ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE)
      (GW : ZRepP.ogrant_at_hz ZRepP.HOOK_HDR L (is_window_blk ist) W (arr_len (is_window st')))
      (sb : block)
      (SBin : In sb LB)
      (SB0 : blk_addr sb <= S)
      (SB1 : S + 7176 <= blk_addr sb + blk_size sb)
      (SBR0 : 0 < blk_addr sb)
      (SBR1 : blk_addr sb mod 16 = 0)
      (SBR2 : 0 <= blk_size sb)
      (SBR3 : blk_addr sb + blk_size sb <= ATOP)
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
      (SC : IS6P.is6_scalars m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head st' h))
      (MUF : munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1)
      (WMF : wmono psegsS m m1)
      (junk0 : list byte)
      (ZST : rw_cells psegsS m1 (pv + 56) [C8 (Z_to_bv 64 S)])
      (ISTRM : rw_cells psegsS m1 S [C8 (Z_to_bv 64 pv)])
      (IMODE : rw_cells psegsS m1 (S + 8) [C4 (Z_to_bv 64 (is_mode ist))])
      (B0 : 16180 <= is_mode ist)
      (B1 : is_mode ist <= 16211)
      (H0 : is_whave st' <> 0)
      (B9 : is_whave st' <> 0)
      (WNZ : W <> 0)
      (WHL : is_whave st' <= arr_len (is_window st'))
      (WB1 : W + arr_len (is_window st') <= ATOP)
      (WB2 : 0 < W)
      (n1 : Z := is_whave st' - is_wnext st')
      (DC1 : rw_cells psegsS m1 dict [CB (Z.to_nat n1) (firstn (Z.to_nat n1) junk)])
      (LJ : length junk = Z.to_nat 32768)
      (WSEP : W + arr_len (is_window st') <= dict \/ dict + 32768 <= W)
      (SSEP : S + 7176 <= dict \/ dict + 32768 <= S)
      (SPR : 0 <= bv_unsigned sp < 2 ^ 64)
      (t0c : word)
      (t1c : word)
      (t2c : word)
      (a1c : word)
      (a2c : word)
      (a3c : word)
      (a4c : word)
      (a5c : word)
      (a6c : word)
      (a7c : word)
      (t3c : word)
      (t4c : word)
      (t5c : word)
      (t6c : word)
      (m2 : mem)
      (MU2 : munch [(dict, dict + n1)] m1 m2)
      (WM2 : wmono psegsS m1 m2)
      (SB2 : bytes_at psegsS m2 (W + is_wnext st') (to_bytes (arr_slice (is_window st') (is_wnext st') n1)))
      (DC2a : rw_cells psegsS m2 (dict + is_whave st' + - is_wnext st') [CB (Z.to_nat (is_wnext st')) (firstn (Z.to_nat (is_wnext st')) (skipn (Z.to_nat n1) junk))])
      (t0d : word)
      (t1d : word)
      (t2d : word)
      (a1d : word)
      (a2d : word)
      (a3d : word)
      (a4d : word)
      (a5d : word)
      (a6d : word)
      (a7d : word)
      (t3d : word)
      (t4d : word)
      (t5d : word)
      (t6d : word)
      (m3 : mem)
      (MU3 : munch [(dict + is_whave st' + - is_wnext st', dict + is_whave st' + - is_wnext st' + is_wnext st')] m2 m3)
      (WM3 : wmono psegsS m2 m3)
      (m0 : mem)
      (mf : mem := m0)
      (MI3 : mem_inv psegsS mf)
      (MU4 : munch [(dlp, dlp + 4)] m3 mf)
      (WM4 : wmono psegsS m3 mf)
      (DLC : rw_cells psegsS mf dlp [C4 (Z_to_bv 64 (is_whave st'))])
      (DCn : rw_cells psegsS mf dict [CB (Z.to_nat n1) (to_bytes (arr_slice (is_window st') (is_wnext st') n1))])
      (DC2b : rw_cells psegsS mf (dict + is_whave st' + - is_wnext st' + Z.of_nat (Z.to_nat (is_wnext st'))) [CB (Z.to_nat 32768 - Z.to_nat n1 - Z.to_nat (is_wnext st')) (skipn (Z.to_nat (is_wnext st')) (skipn (Z.to_nat n1) junk))])
      (DCm : rw_cells psegsS mf (dict + is_whave st' + - is_wnext st') [CB (Z.to_nat (is_wnext st')) (to_bytes (arr_slice (is_window st') 0 (is_wnext st')))])
      (ST : stk psegsS mf lo (bv_unsigned sp))
      (dd : list Z := arr_slice (is_window ist) (is_wnext ist) (is_whave ist - is_wnext ist) ++ arr_slice (is_window ist) 0 (is_wnext ist))
      (CK : Inflate.inflateStateCheck ist = false)
      (EDD : to_bytes dd = to_bytes (arr_slice (is_window st') (is_wnext st') n1) ++ to_bytes (arr_slice (is_window st') 0 (is_wnext st')))
      (LDD : length dd = Z.to_nat (is_whave st'))
      (MUALL : munch [(dict, dict + 32768); (dlp, dlp + 4); (lo, bv_unsigned sp)] m mf)
      (WMALL : wmono psegsS m mf),
    exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6d) TEmpty) (Some a5d) TEmpty) (Some t2d) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (is_whave st'))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7d) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0d) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3d) (TNode TEmpty (Some t4d) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6d) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 dlp)) (TNode TEmpty (Some t3d) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1d) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4d) (TNode TEmpty (Some t5d) TEmpty))))) F (ret_pc ra) fc None mf (seg_rom psegsS) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) F (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ - (2147483648) <= Z_OK < 2147483648 /\ Forall (fun b : Z => 0 <= b < 256) dd /\ zlength dd <= 32768 /\ munch [(dict, dict + 32768); (dlp, dlp + 4); (lo, bv_unsigned sp)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rw_cells psegsS m' dict [CB (Z.to_nat 32768) (to_bytes dd ++ skipn (length dd) junk)] /\ rw_cells psegsS m' dlp [C4 (if Z_OK =? Z_OK then Z_to_bv 64 (zlength dd) else jl)] /\ ZiRepP.srep_inf m' L HA pv z ist.
  Proof using rc.
    intros st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl SR HP AUX m1 ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z IBL D0 DIMG DIMA DLO DL4 DLAB SPDL DPV DLPV DFP st' WH32 SR0 S W h SQ SAt WRS S8 SLO SHI PV0 PV8 PVH MR AL ERRh EMD ESB EWB GS GW sb SBin SB0 SB1 SBR0 SBR1 SBR2 SBR3 WBR PVB E ALW WIN WDWi EWH EWN WNH WLIVE' SC MUF WMF junk0 ZST ISTRM IMODE B0 B1 H0 B9 WNZ WHL WB1 WB2 n1 DC1 LJ WSEP SSEP SPR t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m2 MU2 WM2 SB2 DC2a t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d m3 MU3 WM3 m0 mf MI3 MU4 WM4 DLC DCn DC2b DCm ST dd CK EDD LDD MUALL WMALL.
      do 16 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; lia|].
      split.
      { unfold dd. apply Forall_app. split.    
        -  
          apply arr_slice_nat_bytesPg. intros i Hi. rewrite Z2Nat.id in Hi by lia_aPg.
          rewrite <- (WIN i) by lia_aPg. pose proof SAt as (_ & _ & _ & _ & _ & RG & _). unfold ZiRepP.isk_ranges in RG.
          decompose [and] RG. match goal with H : forall i, 0 <= i < arr_len (is_window st') -> _ |- _ => apply H end. first [ solve [ clear - Hi WNH WHL EWH EWN; lia ] | lia_aPg ].
        - apply arr_slice_nat_bytesPg. intros i Hi. rewrite Z2Nat.id in Hi by lia_aPg.
          rewrite <- (WIN i) by lia_aPg. pose proof SAt as (_ & _ & _ & _ & _ & RG & _). unfold ZiRepP.isk_ranges in RG.
          decompose [and] RG. match goal with H : forall i, 0 <= i < arr_len (is_window st') -> _ |- _ => apply H end. first [ solve [ clear - Hi WNH WHL EWH EWN; lia ] | lia_aPg ]. }
      split; [unfold zlength; rewrite LDD; lia|].
      split; [exact MUALL|]. split; [exact WMALL|]. split; [assumption|]. split; [assumption|].
      split.
      { eapply rw_cells_transport; [exact ERRh| exact MUALL| exact WMALL|]. cbn [disjoint_from]. simpl_sizes. unfold hide in DIMG. unfold RERRNO in *. first [ solve [ clear - DIMG ATL AL LOSP SPDL; lia ] | lia ]. }
      split.
      { unfold hide in DIMA. eapply rauxv_ok_frame; [exact AUX| exact MUALL| exact WMALL|].
        unfold RAUXV_CELL in *. constructor. 1: cbn [fst snd]; lia_aPg. constructor. 1: cbn [fst snd]; lia_aPg. constructor. 1: cbn [fst snd]; lia_aPg. constructor. }
      split.
      {  
        assert (DCALL : rw_cells psegsS mf dict
                  ([CB (Z.to_nat n1) (to_bytes (arr_slice (is_window st') (is_wnext st') n1))]
                   ++ [CB (Z.to_nat (is_wnext st')) (to_bytes (arr_slice (is_window st') 0 (is_wnext st')))]
                   ++ [CB (Z.to_nat 32768 - Z.to_nat n1 - Z.to_nat (is_wnext st')) (skipn (Z.to_nat (is_wnext st')) (skipn (Z.to_nat n1) junk))])).
        { apply (proj2 (Startup_kit.rw_cells_app psegsS mf dict _ _)). split; [exact DCn|].
          apply (proj2 (Startup_kit.rw_cells_app psegsS mf _ _ _)). cbn [cells_size csize Nat.add]. split.
          - replace (dict + Z.of_nat (Z.to_nat n1 + 0)) with (dict + is_whave st' + - is_wnext st') by (first [ solve [ clear - WNH WH32; lia ] | lia ]). exact DCm.
          - cbn [cells_size csize Nat.add].
            replace (dict + Z.of_nat (Z.to_nat n1 + 0) + Z.of_nat (Z.to_nat (is_wnext st') + 0))
              with (dict + is_whave st' + - is_wnext st' + Z.of_nat (Z.to_nat (is_wnext st')))
              by (first [ solve [ clear - WNH WH32; lia ] | lia_aPg ]).
            exact DC2b. }
        eapply rw_cells_recast; [exact DCALL| | |].
        - cbn. split; [|exact I]. rewrite length_app, length_skipn, LDD, LJ. unfold to_bytes. rewrite length_map, LDD. first [ solve [ clear - WNH WH32; lia ] | lia ].
        - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite EDD, LDD, skipn_skipn, <- !app_assoc.
          replace (Z.to_nat (is_wnext st') + Z.to_nat n1)%nat with (Z.to_nat (is_whave st'))
            by (first [ solve [ clear - WNH WH32; lia ] | lia_aPg ]). reflexivity.
        - cbn [cells_size csize app]. first [ solve [ clear - WNH WH32; lia ] | lia_aPg ]. }
      split.
      { rewrite Z.eqb_refl. cbv iota. unfold zlength. rewrite LDD, Z2Nat.id by lia. exact DLC. }
      eapply ZiLawsP.srep_inf_frame_ok; [exact SR0|].
      intros a [Ha|Ha].
      + unfold fp_strm, DslZlib.SIZEOF_z_stream in Ha. cbn in Ha.
        apply MUALL. rewrite wa_unsigned by lia. cbn [outside]. unfold hide in DPV, DLPV, PVB. change ZSTRM_SIZE' with 112 in DPV, DLPV.
        first [ solve [ clear - Ha DPV DLPV PVB ATL LOSP; lia ] | lia_aPg ].
      + destruct Ha as (b & blk & Hb & Lb & Ha).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (IBL b blk Hb Lb)) as (BR0 & BR1 & BR2 & BR3 & BR4).
        apply MUALL. rewrite wa_unsigned by (clear - Ha BR0 BR3 ATL LOSP SPAB AB; lia). cbn [outside].
        pose proof (DFP a (ex_intro _ b (ex_intro _ blk (conj Hb (conj Lb Ha))))) as DA.
        first [ solve [ clear - DA Ha BR3 ATL LOSP SPDL; lia ] | lia_aPg ].    
  Qed.
   
  Local Notation ATOP_MIN_lit := (ltac:(let v := eval vm_compute in RunConst.ATOP_MIN in exact v)) (only parsing).
  Local Notation f_inflateGetDictionary_p64 := (ltac:(let v := eval vm_compute in (AddrPS.f_inflateGetDictionary + 0x64)%Z in exact v)) (only parsing).
  Local Notation f_inflateGetDictionary_p94 := (ltac:(let v := eval vm_compute in (AddrPS.f_inflateGetDictionary + 0x94)%Z in exact v)) (only parsing).
  Local Notation f_inflateGetDictionary_pb0 := (ltac:(let v := eval vm_compute in (AddrPS.f_inflateGetDictionary + 0xb0)%Z in exact v)) (only parsing).
  Lemma getdict_b2b :
    forall (st :
        PState)
      (LB :
        list block)
      (L :
        forall _ : N, option block)
      (HA :
        forall _ : Z, option Z)
      (m :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))),
            option (bv (Npos (xO (xO (xO xH))))))
      (F :
        bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (fc :
        bv (Npos (xO (xO (xO (xO (xO xH)))))))
      (errv :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (ra :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (sp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (gp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (tp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t0 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t1 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t2 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s0 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s1 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s2 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s8 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s9 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s10 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s11 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (lo :
        Z)
      (ab :
        Z)
      (pv :
        Z)
      (dict :
        Z)
      (dlp :
        Z)
      (z :
        zstrm)
      (ist :
        inflate_state)
      (junk :
        list (bv (Npos (xO (xO (xO xH))))))
      (jl :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (SR :
        ZiRepP.srep_inf m L HA pv z ist)
      (HP :
        @RHEAP rc st LB m)
      (AUX :
        @rauxv_ok rc m ab)
      (m1 :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))),
            option (bv (Npos (xO (xO (xO xH))))))
      (ATL :
        Z.le (@ATOP rc) lo)
      (LOSP :
        Z.le
              (Z.add lo
                 (Zpos
                    (xO
                       (xO
                          (xO
                             (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))
              (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp))
      (SPAB :
        Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) ab)
      (AB :
        Z.le ab (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (SP16 :
        @eq Z
              (Z.modulo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zpos (xO (xO (xO (xO xH))))))
              Z0)
      (TP :
        @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) tp
              (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP))
      (RAE :
        @eq Z
              (Z.modulo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) ra)
                 (Zpos (xO xH)))
              Z0)
      (FRM :
        frm0 fc)
      (PVz :
        Z.lt Z0 pv)
      (PV8z :
        @eq Z (Z.modulo pv (Zpos (xO (xO (xO xH))))) Z0)
      (PVR :
        hide
              (rclient_range LB
                 (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) pv
                 ZSTRM_SIZE'))
      (IBL :
        forall (b : N) (blk : block) (_ : @In N b (inf_blks ist))
              (_ : @eq (option block) (L b) (@Some block blk)),
            @In block blk LB)
      (D0 :
        Z.lt Z0 dict)
      (DIMG :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    RERRNO)
                 (Z.le (Z.add RERRNO (Zpos (xO (xO xH)))) dict)))
      (DIMA :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    RAUXV_CELL)
                 (Z.le (Z.add RAUXV_CELL (Zpos (xO (xO (xO xH))))) dict)))
      (DLO :
        Z.le
              (Z.add dict
                 (Zpos
                    (xO
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
              lo)
      (DL4 :
        @eq Z (Z.modulo dlp (Zpos (xO (xO xH)))) Z0)
      (DLAB :
        Z.le (Z.add dlp (Zpos (xO (xO xH)))) ab)
      (SPDL :
        Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) dlp)
      (DLD :
        hide
              (or (Z.le (Z.add dlp (Zpos (xO (xO xH)))) dict)
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    dlp)))
      (DPV :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    pv)
                 (Z.le (Z.add pv ZSTRM_SIZE') dict)))
      (DLPV :
        hide
              (or (Z.le (Z.add dlp (Zpos (xO (xO xH)))) pv)
                 (Z.le (Z.add pv ZSTRM_SIZE') dlp)))
      (DFP :
        forall (a : Z) (_ : fp_blks L (inf_blks ist) a),
            not
              (and (Z.le dict a)
                 (Z.lt a
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))
      (st' :
        inflate_state)
      (WH32 :
        Z.le (is_whave st')
              (Zpos
                 (xO
                    (xO
                       (xO
                          (xO
                             (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
      (SR0 :
        ZiRepP.srep_inf m L HA pv z ist)
      (S :
        Z)
      (W :
        Z)
      (h :
        Z)
      (SQ :
        InflateIeq.SEQ ist st')
      (SAt :
        ZiRepP.srep_inf_at m L HA pv z st' S W h)
      (WRS :
        wr_at psegsS m1 S
              (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (S8 :
        @eq Z (Z.modulo S (Zpos (xO (xO (xO xH))))) Z0)
      (SLO :
        and (Z.lt Z0 S)
              (or
                 (Z.le
                    (Z.add S
                       (Zpos
                          (xO
                             (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
                    (Zpos
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))
                 (Z.le
                    AddrPS.img_hi
                    S)))
      (SHI :
        Z.le
              (Z.add S
                 (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
              (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (PV0 :
        Z.lt Z0 pv)
      (PV8 :
        @eq Z (Z.modulo pv (Zpos (xO (xO (xO xH))))) Z0)
      (PVH :
        Z.le (Z.add pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO xH))))))
              (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))
      (MR :
        and
              (Z.le
                 (Zpos
                    (xO
                       (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))
                 (is_mode ist))
              (Z.le (is_mode ist)
                 (Zpos
                    (xI
                       (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))))
      (AL :
        Z.le
              ATOP_MIN_lit
              (@ATOP rc))
      (ERRh :
        hide (rw_cells psegsS m RERRNO (@cons cell (C4 errv) (@nil cell))))
      (EMD :
        @eq Z (is_mode st') (is_mode ist))
      (ESB :
        @eq Prog.blk (is_self_blk st') (is_self_blk ist))
      (EWB :
        @eq (option Prog.blk) (is_window_blk st') (is_window_blk ist))
      (GS :
        ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE)
      (GW :
        ZRepP.ogrant_at_hz ZRepP.HOOK_HDR L (is_window_blk ist) W
              (@arr_len Z (is_window st')))
      (sb :
        block)
      (SBin :
        @In block sb LB)
      (SB0 :
        Z.le (blk_addr sb) S)
      (SB1 :
        Z.le
              (Z.add S
                 (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
              (Z.add (blk_addr sb) (blk_size sb)))
      (SBR0 :
        Z.lt Z0 (blk_addr sb))
      (SBR1 :
        @eq Z (Z.modulo (blk_addr sb) (Zpos (xO (xO (xO (xO xH)))))) Z0)
      (SBR2 :
        Z.le Z0 (blk_size sb))
      (SBR3 :
        Z.le (Z.add (blk_addr sb) (blk_size sb)) (@ATOP rc))
      (SBR4 :
        hide
              (or
                 (Z.le (Z.add (blk_addr sb) (blk_size sb))
                    (Zpos
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))
                 (Z.le
                    AddrPS.img_hi
                    (blk_addr sb))))
      (WBR :
        forall _ : not (@eq Z W Z0),
            and (Z.le (Z.add W (@arr_len Z (is_window st'))) (@ATOP rc)) (Z.lt Z0 W))
      (PVB :
        hide
              (or (Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) pv)
                 (Z.le (Z.add pv (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (@ATOP rc))))
      (E :
        @eq
              (prod
                 (prod
                    (prod
                       (prod
                          (prod
                             (prod
                                (prod
                                   (prod
                                      (prod
                                         (prod
                                            (prod
                                               (prod
                                                  (prod
                                                     (prod
                                                        (prod
                                                         (prod
                                                         (prod
                                                         (prod (prod (prod Z Z) Z) Z)
                                                         Z) Z) Z)
                                                        Z)
                                                     Z)
                                                  Z)
                                               Z)
                                            Z)
                                         (option Prog.blk))
                                      Z)
                                   Z)
                                codeptr)
                             codeptr)
                          Z)
                       Z)
                    Z)
                 Prog.blk)
              (InflateIeq.icoreq st') (InflateIeq.icoreq ist))
      (ALW :
        @eq Z (@arr_len Z (is_window st')) (@arr_len Z (is_window ist)))
      (WIN :
        forall (i : Z) (_ : and (Z.le Z0 i) (Z.lt i (is_whave ist))),
            @eq Z (@arr_get Z (is_window st') i) (@arr_get Z (is_window ist) i))
      (WDWi :
        InflateIeq.WDW ist)
      (EWH :
        @eq Z (is_whave st') (is_whave ist))
      (EWN :
        @eq Z (is_wnext st') (is_wnext ist))
      (WNH :
        and (Z.le Z0 (is_wnext st')) (Z.le (is_wnext st') (is_whave st')))
      (WLIVE' :
        forall _ : not (@eq Z (is_whave st') Z0),
            and (not (@eq Z W Z0)) (Z.le (is_whave st') (@arr_len Z (is_window st'))))
      (SC :
        IS6P.is6_scalars m S (ISLayout.ISP pv W) (iset_head st' h))
      (MUF :
        munch
              (@cons (prod Z Z)
                 (@pair Z Z
                    (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                       (Zneg (xO (xO (xO (xO (xO xH)))))))
                    (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp))
                 (@nil (prod Z Z)))
              m m1)
      (WMF :
        wmono psegsS m m1)
      (junk0 :
        list (bv (Npos (xO (xO (xO xH))))))
      (ZST :
        rw_cells psegsS m1 (Z.add pv (Zpos (xO (xO (xO (xI (xI xH)))))))
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S))
                 (@nil cell)))
      (ISTRM :
        rw_cells psegsS m1 S
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv))
                 (@nil cell)))
      (IMODE :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xO xH)))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_mode ist)))
                 (@nil cell)))
      (B0 :
        Z.le
              (Zpos
                 (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))
              (is_mode ist))
      (B1 :
        Z.le (is_mode ist)
              (Zpos
                 (xI (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))
      (H0 :
        not (@eq Z (is_whave st') Z0))
      (B9 :
        not (@eq Z (is_whave st') Z0))
      (WNZ :
        not (@eq Z W Z0))
      (WHL :
        Z.le (is_whave st') (@arr_len Z (is_window st')))
      (WB1 :
        Z.le (Z.add W (@arr_len Z (is_window st'))) (@ATOP rc))
      (WB2 :
        Z.lt Z0 W)
      (DC1 :
        rw_cells psegsS m1 dict
              (@cons cell
                 (CB (Z.to_nat (Z.sub (is_whave st') (is_wnext st')))
                    (@firstn (bv (Npos (xO (xO (xO xH)))))
                       (Z.to_nat (Z.sub (is_whave st') (is_wnext st'))) junk))
                 (@nil cell)))
      (LJ :
        @eq nat (@length (bv (Npos (xO (xO (xO xH))))) junk)
              (Z.to_nat
                 (Zpos
                    (xO
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))
      (WSEP :
        or (Z.le (Z.add W (@arr_len Z (is_window st'))) dict)
              (Z.le
                 (Z.add dict
                    (Zpos
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                 W))
      (SSEP :
        or
              (Z.le
                 (Z.add S
                    (Zpos
                       (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
                 dict)
              (Z.le
                 (Z.add dict
                    (Zpos
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                 S))
      (SPR :
        and (Z.le Z0 (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp))
              (Z.lt (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
      (t0c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t1c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t2c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a1c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a2c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a3c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a4c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a5c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a6c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a7c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t3c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t4c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t5c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t6c :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (m2 :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))),
            option (bv (Npos (xO (xO (xO xH))))))
      (MU2 :
        munch
              (@cons (prod Z Z)
                 (@pair Z Z dict (Z.add dict (Z.sub (is_whave st') (is_wnext st'))))
                 (@nil (prod Z Z)))
              m1 m2)
      (WM2 :
        wmono psegsS m1 m2)
      (MI2 :
        mem_inv psegsS m2)
      (DCn :
        rw_cells psegsS m2 dict
              (@cons cell
                 (CB (Z.to_nat (Z.sub (is_whave st') (is_wnext st')))
                    (to_bytes
                       (@arr_slice Z (is_window st') (is_wnext st')
                          (Z.sub (is_whave st') (is_wnext st')))))
                 (@nil cell)))
      (SB2 :
        bytes_at psegsS m2 (Z.add W (is_wnext st'))
              (to_bytes
                 (@arr_slice Z (is_window st') (is_wnext st')
                    (Z.sub (is_whave st') (is_wnext st')))))
      (CWH :
        rw_cells psegsS m2 (Z.add S (Zpos (xO (xO (xI (xI (xO (xO xH))))))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_whave st')))
                 (@nil cell)))
      (CWN :
        rw_cells psegsS m2 (Z.add S (Zpos (xO (xO (xO (xO (xI (xO xH))))))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_wnext st')))
                 (@nil cell)))
      (CWP :
        rw_cells psegsS m2 (Z.add S (Zpos (xO (xO (xO (xI (xI (xO xH))))))))
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) W))
                 (@nil cell)))
      (FR :
        rw_cells psegsS m2
              (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zneg (xO (xO (xO (xO (xO xH)))))))
              (@cons cell (C8 s2)
                 (@cons cell (C8 s1)
                    (@cons cell (C8 s0) (@cons cell (C8 ra) (@nil cell))))))
      (DLC :
        rw_cells psegsS m2 dlp (@cons cell (C4 jl) (@nil cell)))
      (DC2 :
        rw_cells psegsS m2
              (Z.add dict (Z.of_nat (Z.to_nat (Z.sub (is_whave st') (is_wnext st')))))
              (@cons cell
                 (CB
                    (Init.Nat.sub
                       (Z.to_nat
                          (Zpos
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO
                                                        (xO
                                                         (xO (xO (xO (xO (xO xH)))))))))))))))))
                       (Z.to_nat (Z.sub (is_whave st') (is_wnext st'))))
                    (@skipn (bv (Npos (xO (xO (xO xH)))))
                       (Z.to_nat (Z.sub (is_whave st') (is_wnext st'))) junk))
                 (@nil cell)))
      (ST :
        stk psegsS m2 lo
              (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zneg (xO (xO (xO (xO (xO xH))))))))
      (WC2 :
        MemRel.cells psegsS m2 W (Zpos xH) (Datatypes.S O)
              (@arr_len Z (is_window st')) (@arr_get Z (is_window st'))),
    evt psegsS
      (fun ms' : machine_state =>
       match InflateApi2.inflateGetDictionary_m ist return Prop with
       | @pair _ _ rcv dd =>
           @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
             (fun t0' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
              @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                (fun t1' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                 @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                   (fun t2' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                    @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                      (fun a1 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                       @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                         (fun a2 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                          @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                            (fun
                               a3' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                             @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                               (fun
                                  a4' : bv
                                          (Npos
                                             (xO (xO (xO (xO (xO (xO xH))))))) =>
                                @ex
                                  (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                                  (fun
                                     a5' : bv
                                             (Npos
                                                (xO (xO (xO (xO (xO (xO xH))))))) =>
                                   @ex
                                     (bv
                                        (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                                     (fun
                                        a6' : bv
                                                (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                      @ex
                                        (bv
                                           (Npos
                                              (xO (xO (xO (xO (xO (xO xH))))))))
                                        (fun
                                           a7' : bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                         @ex
                                           (bv
                                              (Npos
                                                 (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                           (fun
                                              t3' : 
                                               bv
                                                 (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                            @ex
                                              (bv
                                                 (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                              (fun
                                                 t4' : 
                                                  bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                               @ex
                                                 (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                 (fun
                                                   t5' : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                                  @ex
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (fun
                                                   t6' : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                                   @ex
                                                   (bv
                                                   (Npos
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   (fun
                                                   fc' : 
                                                   bv
                                                   (Npos
                                                   (xO (xO (xO (xO (xO xH)))))) =>
                                                   @ex
                                                   (forall
                                                   _ : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))),
                                                   option
                                                   (bv (Npos (xO (xO (xO xH))))))
                                                   (fun
                                                   m' : 
                                                   forall
                                                   _ : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))),
                                                   option
                                                   (bv (Npos (xO (xO (xO xH))))) =>
                                                   and
                                                   (@eq machine_state ms'
                                                   (MS
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t6')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a5')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t2')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s7)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   gp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s3)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a1)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s11)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   ra)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a7')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s1)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s9)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t0')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s5)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a3')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t4')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))
                                                   (@None
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a6')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s0)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s8)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   tp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s4)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a2)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t3')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   sp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s2)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (Z_to_bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   rcv))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s10)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t1')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s6)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a4')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t5')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))
                                                   F (ret_pc ra) fc'
                                                   (@None
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   m' (seg_rom psegsS)))
                                                   (and 
                                                   (frm0 fc')
                                                   (and
                                                   (and
                                                   (Z.le
                                                   (Z.opp
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))
                                                   rcv)
                                                   (Z.lt rcv
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))
                                                   (and
                                                   (@Forall Z
                                                   (fun b : Z =>
                                                   and 
                                                   (Z.le Z0 b)
                                                   (Z.lt b
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   dd)
                                                   (and
                                                   (Z.le 
                                                   (@zlength Z dd)
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))
                                                   (and
                                                   (munch
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z dict
                                                   (Z.add dict
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))))))
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z dlp
                                                   (Z.add dlp
                                                   (Zpos (xO (xO xH)))))
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z lo
                                                   (@bv_unsigned
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   sp)) 
                                                   (@nil (prod Z Z))))) m m')
                                                   (and 
                                                   (wmono psegsS m m')
                                                   (and 
                                                   (mem_inv psegsS m')
                                                   (and
                                                   (stk psegsS m' lo
                                                   (@bv_unsigned
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   sp))
                                                   (and
                                                   (rw_cells psegsS m' RERRNO
                                                   (@cons cell 
                                                   (C4 errv) 
                                                   (@nil cell)))
                                                   (and 
                                                   (@rauxv_ok rc m' ab)
                                                   (and
                                                   (rw_cells psegsS m' dict
                                                   (@cons cell
                                                   (CB
                                                   (Z.to_nat
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))
                                                   (@app
                                                   (bv (Npos (xO (xO (xO xH)))))
                                                   (to_bytes dd)
                                                   (@skipn
                                                   (bv (Npos (xO (xO (xO xH)))))
                                                   (@length Z dd) junk)))
                                                   (@nil cell)))
                                                   (and
                                                   (rw_cells psegsS m' dlp
                                                   (@cons cell
                                                   (C4
                                                   match
                                                   Z.eqb rcv Z_OK
                                                   return
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   with
                                                   | true =>
                                                   Z_to_bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   (@zlength Z dd)
                                                   | false => jl
                                                   end) 
                                                   (@nil cell)))
                                                   (ZiRepP.srep_inf m' L HA pv
                                                   z ist)))))))))))))))))))))))))))))
       end)
      (MS
         (mkR
            (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
               f_inflateGetDictionary_p94)
            (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
               (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                  (Zneg (xO (xO (xO (xO (xO xH))))))))
            gp tp t0c t1c t2c
            (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S)
            (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) dlp)
            (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) dict) a1c a2c a3c
            a4c a5c a6c a7c
            (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) dict) s3 s4 s5 s6
            s7 s8 s9 s10 s11 t3c t4c t5c t6c)
         F
         (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
            f_inflateGetDictionary_p94)
         fc (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) m2
         (seg_rom psegsS)).
  Proof.
    intros st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl SR HP AUX m1 ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z PVR IBL D0 DIMG DIMA DLO DL4 DLAB SPDL DLD DPV DLPV DFP st' WH32 SR0 S W h SQ SAt WRS S8 SLO SHI PV0 PV8 PVH MR AL ERRh EMD ESB EWB GS GW sb SBin SB0 SB1 SBR0 SBR1 SBR2 SBR3 SBR4 WBR PVB E ALW WIN WDWi EWH EWN WNH WLIVE' SC MUF WMF junk0 ZST ISTRM IMODE B0 B1 H0 B9 WNZ WHL WB1 WB2 DC1 LJ WSEP SSEP SPR t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m2 MU2 WM2 MI2 DCn SB2 CWH CWN CWP FR DLC DC2 ST WC2.
       
      zstep. rewrite (zx32_small (is_whave st')) by lia. zstep. rewrite (zx32_small (is_wnext st')) by lia.
      zstep. zstep. zstep. zstep.
       
      replace (dict + Z.of_nat (Z.to_nat (is_whave st' - is_wnext st'))) with (dict + is_whave st' + - is_wnext st') in DC2 by lia.
      destruct (rw_cells_split_CBPg m2 (dict + is_whave st' + - is_wnext st') (Z.to_nat 32768 - Z.to_nat (is_whave st' - is_wnext st')) (Z.to_nat (is_wnext st')) _ ltac:(first [ solve [ clear - WNH WH32; lia ] | lia_aPg ]) DC2)
        as (DC2a & DC2b).
      clear DC2.
      eapply (memcpy_ZnPg _ m2) with (D := dict + is_whave st' + - is_wnext st') (Sr := W) (n := is_wnext st')
        (src := to_bytes (arr_slice (is_window st') 0 (is_wnext st'))).
       
      1: lia_aPg. 1: lia_aPg. 1: lia_aPg. 1: lia_aPg. 1: lia_aPg.
      1: rewrite <- (Z.add_0_r W) at 1; apply (cells1_bytes_atPg m2 W (arr_len (is_window st'))); [exact WC2| lia_aPg| lia_aPg| lia_aPg| lia_aPg| lia_aPg].
      1: unfold to_bytes, arr_slice; rewrite length_map, arr_slice_nat_lengthPg; reflexivity.
      1: exact DC2a.
      1: lia_aPg.
      1: exact MI2.
      intros t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d m3 MU3 WM3 MI3 DCm SB3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymPS.s_inflateGetDictionary + 0xac)%Z)))) with (Z_to_bv 64 (symaddr ((SymPS.s_inflateGetDictionary + 0xac)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      tr_cellsPg CWH MU3 WM3. tr_cellsPg FR MU3 WM3. tr_cellsPg DLC MU3 WM3. tr_cellsPg DCn MU3 WM3.
      tr_cellsPg_by DC2b MU3 WM3 ltac:(first [ solve [ clear - WNH WH32; lia ] | lia_aPg ]).
      eapply stk_transport_disjoint in ST; [| exact MU3| exact WM3| cbn [disjoint_from]; lia].
      clear MI2 WC2 CWN CWP.
       
      zstep. zstep. zstep. lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:B14 end. 1: exfalso; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.zify_cond B14; first [ solve [ clear - B14 SPDL DLAB AB LOSP ATL AL; lia ] | lia ]. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.zify_cond B14.
      zstep. rewrite (Stdio_pure.sx32_small (is_whave st')) by lia.
      hide_hPg MUF. hide_hPg MU2. hide_hPg MU3. hide_hPg WMF. hide_hPg WM2. hide_hPg WM3.
      

      clear SB3 CWH. hide_hPg DCn. hide_hPg DC2b. hide_hPg DCm.
      pose proof (munch_refl [(dlp, dlp + 4)] m3) as MU4. pose proof (wmono_refl psegsS m3) as WM4.
      zstep.
      unfold hide in DCn, DC2b, DCm. tr_cellsPg DCn MU4 WM4.
      tr_cellsPg_by DC2b MU4 WM4 ltac:(first [ solve [ clear - DLO SPDL LOSP WNH WH32; lia ] | lia_aPg ]).
      tr_cellsPg DCm MU4 WM4.
       
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
      apply evt_done.
      match goal with |- context [MS _ _ _ _ None ?mm (seg_rom psegsS) = _] => set (mf := mm) in * end.
      unfold hide in MUF, MU2, MU3, WMF, WM2, WM3, ERRh. clear PVR DLD SBR4.
       
      set (n1 := is_whave st' - is_wnext st') in *.
      set (dd := arr_slice (is_window ist) (is_wnext ist) (is_whave ist - is_wnext ist) ++ arr_slice (is_window ist) 0 (is_wnext ist)).
      assert (CK : Inflate.inflateStateCheck ist = false).
      { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
      replace (InflateApi2.inflateGetDictionary_m ist) with (Z_OK, dd)
        by (unfold InflateApi2.inflateGetDictionary_m; rewrite CK, (proj2 (Z.eqb_neq (is_whave ist) 0) ltac:(rewrite <- EWH; exact H0)); reflexivity).
      cbv beta iota.
       
      assert (EDD : to_bytes dd = to_bytes (arr_slice (is_window st') (is_wnext st') n1) ++ to_bytes (arr_slice (is_window st') 0 (is_wnext st'))).
      { unfold dd, to_bytes, n1. rewrite map_app. rewrite <- EWH, <- EWN. unfold arr_slice. f_equal; f_equal.
        - apply arr_slice_nat_extPg. intros i Hi. symmetry. apply WIN. rewrite Z2Nat.id in Hi by lia. lia.
        - apply arr_slice_nat_extPg. intros i Hi. symmetry. apply WIN. rewrite Z2Nat.id in Hi by lia. lia. }
      assert (LDD : length dd = Z.to_nat (is_whave st')).
      { unfold dd, arr_slice. rewrite length_app, !arr_slice_nat_lengthPg. rewrite <- EWH, <- EWN.
        first [ solve [ clear - WNH WH32; lia ] | lia_aPg ]. }
       
      assert (MUALL : munch [(dict, dict + 32768); (dlp, dlp + 4); (lo, bv_unsigned sp)] m mf).
      { intros x Hx. cbn [outside] in Hx.
        rewrite (MU4 x) by (cbn [outside]; split; [first [ solve [ clear - Hx WNH WH32 LOSP SPDL DLO; lia ] | lia_aPg ]| exact I]).
        rewrite (MU3 x) by (cbn [outside]; split; [first [ solve [ clear - Hx WNH WH32 LOSP SPDL DLO; lia ] | lia_aPg ]| exact I]).
        rewrite (MU2 x) by (cbn [outside]; split; [first [ solve [ clear - Hx WNH WH32 LOSP SPDL DLO; lia ] | lia_aPg ]| exact I]).
        rewrite (MUF x) by (cbn [outside]; split; [first [ solve [ clear - Hx LOSP; lia ] | lia_aPg ]| exact I]). reflexivity. }
      assert (WMALL : wmono psegsS m mf) by (eapply wmono_trans; [exact WMF| eapply wmono_trans; [exact WM2| eapply wmono_trans; [exact WM3| exact WM4]]]).
        exact (getdict_post st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl SR HP AUX m1 ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z IBL D0 DIMG DIMA DLO DL4 DLAB SPDL DPV DLPV DFP st' WH32 SR0 S W h SQ SAt WRS S8 SLO SHI PV0 PV8 PVH MR AL ERRh EMD ESB EWB GS GW sb SBin SB0 SB1 SBR0 SBR1 SBR2 SBR3 WBR PVB E ALW WIN WDWi EWH EWN WNH WLIVE' SC MUF WMF junk0 ZST ISTRM IMODE B0 B1 H0 B9 WNZ WHL WB1 WB2 DC1 LJ WSEP SSEP SPR t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m2 MU2 WM2 SB2 DC2a t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d m3 MU3 WM3 m0 MI3 MU4 WM4 DLC DCn DC2b DCm ST CK EDD LDD MUALL WMALL).
  Qed.

  Lemma getdict_b2 :
    forall (st :
        PState)
      (LB :
        list block)
      (L :
        forall _ : N, option block)
      (HA :
        forall _ : Z, option Z)
      (m :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))),
            option (bv (Npos (xO (xO (xO xH))))))
      (F :
        bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (fc :
        bv (Npos (xO (xO (xO (xO (xO xH)))))))
      (errv :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (ra :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (sp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (gp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (tp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t0 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t1 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t2 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s0 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s1 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s2 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s8 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s9 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s10 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s11 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (lo :
        Z)
      (ab :
        Z)
      (pv :
        Z)
      (dict :
        Z)
      (dlp :
        Z)
      (z :
        zstrm)
      (ist :
        inflate_state)
      (junk :
        list (bv (Npos (xO (xO (xO xH))))))
      (jl :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (SR :
        ZiRepP.srep_inf m L HA pv z ist)
      (HP :
        @RHEAP rc st LB m)
      (AUX :
        @rauxv_ok rc m ab)
      (m1 :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))),
            option (bv (Npos (xO (xO (xO xH))))))
      (MI :
        mem_inv psegsS m1)
      (ATL :
        Z.le (@ATOP rc) lo)
      (LOSP :
        Z.le
              (Z.add lo
                 (Zpos
                    (xO
                       (xO
                          (xO
                             (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))
              (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp))
      (SPAB :
        Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) ab)
      (AB :
        Z.le ab (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (SP16 :
        @eq Z
              (Z.modulo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zpos (xO (xO (xO (xO xH))))))
              Z0)
      (TP :
        @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) tp
              (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP))
      (RAE :
        @eq Z
              (Z.modulo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) ra)
                 (Zpos (xO xH)))
              Z0)
      (FRM :
        frm0 fc)
      (PVz :
        Z.lt Z0 pv)
      (PV8z :
        @eq Z (Z.modulo pv (Zpos (xO (xO (xO xH))))) Z0)
      (PVR :
        hide
              (rclient_range LB
                 (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) pv
                 ZSTRM_SIZE'))
      (IBL :
        forall (b : N) (blk : block) (_ : @In N b (inf_blks ist))
              (_ : @eq (option block) (L b) (@Some block blk)),
            @In block blk LB)
      (DC :
        rw_cells psegsS m1 dict
              (@cons cell
                 (CB
                    (Z.to_nat
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    junk)
                 (@nil cell)))
      (D0 :
        Z.lt Z0 dict)
      (DIMG :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    RERRNO)
                 (Z.le (Z.add RERRNO (Zpos (xO (xO xH)))) dict)))
      (DIMA :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    RAUXV_CELL)
                 (Z.le (Z.add RAUXV_CELL (Zpos (xO (xO (xO xH))))) dict)))
      (DLO :
        Z.le
              (Z.add dict
                 (Zpos
                    (xO
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
              lo)
      (DLC :
        rw_cells psegsS m1 dlp (@cons cell (C4 jl) (@nil cell)))
      (DL4 :
        @eq Z (Z.modulo dlp (Zpos (xO (xO xH)))) Z0)
      (DLAB :
        Z.le (Z.add dlp (Zpos (xO (xO xH)))) ab)
      (SPDL :
        Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) dlp)
      (DLD :
        hide
              (or (Z.le (Z.add dlp (Zpos (xO (xO xH)))) dict)
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    dlp)))
      (DPV :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    pv)
                 (Z.le (Z.add pv ZSTRM_SIZE') dict)))
      (DLPV :
        hide
              (or (Z.le (Z.add dlp (Zpos (xO (xO xH)))) pv)
                 (Z.le (Z.add pv ZSTRM_SIZE') dlp)))
      (DFP :
        forall (a : Z) (_ : fp_blks L (inf_blks ist) a),
            not
              (and (Z.le dict a)
                 (Z.lt a
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))
      (st' :
        inflate_state)
      (WH32 :
        Z.le (is_whave st')
              (Zpos
                 (xO
                    (xO
                       (xO
                          (xO
                             (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
      (SR0 :
        ZiRepP.srep_inf m L HA pv z ist)
      (S :
        Z)
      (W :
        Z)
      (h :
        Z)
      (SQ :
        InflateIeq.SEQ ist st')
      (SAt :
        ZiRepP.srep_inf_at m L HA pv z st' S W h)
      (WRS :
        wr_at psegsS m1 S
              (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (S8 :
        @eq Z (Z.modulo S (Zpos (xO (xO (xO xH))))) Z0)
      (SLO :
        and (Z.lt Z0 S)
              (or
                 (Z.le
                    (Z.add S
                       (Zpos
                          (xO
                             (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
                    (Zpos
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))
                 (Z.le
                    AddrPS.img_hi
                    S)))
      (SHI :
        Z.le
              (Z.add S
                 (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
              (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (PV0 :
        Z.lt Z0 pv)
      (PV8 :
        @eq Z (Z.modulo pv (Zpos (xO (xO (xO xH))))) Z0)
      (PVH :
        Z.le (Z.add pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO xH))))))
              (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))
      (MR :
        and
              (Z.le
                 (Zpos
                    (xO
                       (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))
                 (is_mode ist))
              (Z.le (is_mode ist)
                 (Zpos
                    (xI
                       (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))))
      (AL :
        Z.le
              ATOP_MIN_lit
              (@ATOP rc))
      (ERRh :
        hide (rw_cells psegsS m RERRNO (@cons cell (C4 errv) (@nil cell))))
      (EMD :
        @eq Z (is_mode st') (is_mode ist))
      (ESB :
        @eq Prog.blk (is_self_blk st') (is_self_blk ist))
      (EWB :
        @eq (option Prog.blk) (is_window_blk st') (is_window_blk ist))
      (GS :
        ZRepP.grant_at_hz ZRepP.HOOK_HDR L (is_self_blk ist) S ZiRepP.IS_SIZE)
      (GW :
        ZRepP.ogrant_at_hz ZRepP.HOOK_HDR L (is_window_blk ist) W
              (@arr_len Z (is_window st')))
      (sb :
        block)
      (SBin :
        @In block sb LB)
      (SB0 :
        Z.le (blk_addr sb) S)
      (SB1 :
        Z.le
              (Z.add S
                 (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
              (Z.add (blk_addr sb) (blk_size sb)))
      (SBR0 :
        Z.lt Z0 (blk_addr sb))
      (SBR1 :
        @eq Z (Z.modulo (blk_addr sb) (Zpos (xO (xO (xO (xO xH)))))) Z0)
      (SBR2 :
        Z.le Z0 (blk_size sb))
      (SBR3 :
        Z.le (Z.add (blk_addr sb) (blk_size sb)) (@ATOP rc))
      (SBR4 :
        hide
              (or
                 (Z.le (Z.add (blk_addr sb) (blk_size sb))
                    (Zpos
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))
                 (Z.le
                    AddrPS.img_hi
                    (blk_addr sb))))
      (WBR :
        forall _ : not (@eq Z W Z0),
            and (Z.le (Z.add W (@arr_len Z (is_window st'))) (@ATOP rc)) (Z.lt Z0 W))
      (PVB :
        hide
              (or (Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) pv)
                 (Z.le (Z.add pv (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (@ATOP rc))))
      (E :
        @eq
              (prod
                 (prod
                    (prod
                       (prod
                          (prod
                             (prod
                                (prod
                                   (prod
                                      (prod
                                         (prod
                                            (prod
                                               (prod
                                                  (prod
                                                     (prod
                                                        (prod
                                                         (prod
                                                         (prod
                                                         (prod (prod (prod Z Z) Z) Z)
                                                         Z) Z) Z)
                                                        Z)
                                                     Z)
                                                  Z)
                                               Z)
                                            Z)
                                         (option Prog.blk))
                                      Z)
                                   Z)
                                codeptr)
                             codeptr)
                          Z)
                       Z)
                    Z)
                 Prog.blk)
              (InflateIeq.icoreq st') (InflateIeq.icoreq ist))
      (ALW :
        @eq Z (@arr_len Z (is_window st')) (@arr_len Z (is_window ist)))
      (WIN :
        forall (i : Z) (_ : and (Z.le Z0 i) (Z.lt i (is_whave ist))),
            @eq Z (@arr_get Z (is_window st') i) (@arr_get Z (is_window ist) i))
      (WDWi :
        InflateIeq.WDW ist)
      (EWH :
        @eq Z (is_whave st') (is_whave ist))
      (EWN :
        @eq Z (is_wnext st') (is_wnext ist))
      (WNH :
        and (Z.le Z0 (is_wnext st')) (Z.le (is_wnext st') (is_whave st')))
      (WLIVE' :
        forall _ : not (@eq Z (is_whave st') Z0),
            and (not (@eq Z W Z0)) (Z.le (is_whave st') (@arr_len Z (is_window st'))))
      (SC :
        IS6P.is6_scalars m S (ISLayout.ISP pv W) (iset_head st' h))
      (MUF :
        munch
              (@cons (prod Z Z)
                 (@pair Z Z
                    (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                       (Zneg (xO (xO (xO (xO (xO xH)))))))
                    (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp))
                 (@nil (prod Z Z)))
              m m1)
      (WMF :
        wmono psegsS m m1)
      (ST :
        stk psegsS m1 lo
              (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zneg (xO (xO (xO (xO (xO xH))))))))
      (junk0 :
        list (bv (Npos (xO (xO (xO xH))))))
      (FR :
        rw_cells psegsS m1
              (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zneg (xO (xO (xO (xO (xO xH)))))))
              (@cons cell (C8 s2)
                 (@cons cell (C8 s1)
                    (@cons cell (C8 s0) (@cons cell (C8 ra) (@nil cell))))))
      (ZST :
        rw_cells psegsS m1 (Z.add pv (Zpos (xO (xO (xO (xI (xI xH)))))))
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S))
                 (@nil cell)))
      (ISTRM :
        rw_cells psegsS m1 S
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv))
                 (@nil cell)))
      (IMODE :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xO xH)))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_mode ist)))
                 (@nil cell)))
      (CWH :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xI (xI (xO (xO xH))))))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_whave st')))
                 (@nil cell)))
      (CWN :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xO (xO (xI (xO xH))))))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_wnext st')))
                 (@nil cell)))
      (CWP :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xO (xI (xI (xO xH))))))))
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) W))
                 (@nil cell)))
      (B0 :
        Z.le
              (Zpos
                 (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))
              (is_mode ist))
      (B1 :
        Z.le (is_mode ist)
              (Zpos
                 (xI (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))
      (H0 :
        not (@eq Z (is_whave st') Z0)),
    evt psegsS
      (fun ms' : machine_state =>
       match InflateApi2.inflateGetDictionary_m ist return Prop with
       | @pair _ _ rcv dd =>
           @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
             (fun t0' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
              @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                (fun t1' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                 @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                   (fun t2' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                    @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                      (fun a1 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                       @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                         (fun a2 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                          @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                            (fun
                               a3' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                             @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                               (fun
                                  a4' : bv
                                          (Npos
                                             (xO (xO (xO (xO (xO (xO xH))))))) =>
                                @ex
                                  (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                                  (fun
                                     a5' : bv
                                             (Npos
                                                (xO (xO (xO (xO (xO (xO xH))))))) =>
                                   @ex
                                     (bv
                                        (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                                     (fun
                                        a6' : bv
                                                (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                      @ex
                                        (bv
                                           (Npos
                                              (xO (xO (xO (xO (xO (xO xH))))))))
                                        (fun
                                           a7' : bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                         @ex
                                           (bv
                                              (Npos
                                                 (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                           (fun
                                              t3' : 
                                               bv
                                                 (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                            @ex
                                              (bv
                                                 (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                              (fun
                                                 t4' : 
                                                  bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                               @ex
                                                 (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                 (fun
                                                   t5' : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                                  @ex
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (fun
                                                   t6' : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                                   @ex
                                                   (bv
                                                   (Npos
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   (fun
                                                   fc' : 
                                                   bv
                                                   (Npos
                                                   (xO (xO (xO (xO (xO xH)))))) =>
                                                   @ex
                                                   (forall
                                                   _ : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))),
                                                   option
                                                   (bv (Npos (xO (xO (xO xH))))))
                                                   (fun
                                                   m' : 
                                                   forall
                                                   _ : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))),
                                                   option
                                                   (bv (Npos (xO (xO (xO xH))))) =>
                                                   and
                                                   (@eq machine_state ms'
                                                   (MS
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t6')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a5')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t2')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s7)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   gp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s3)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a1)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s11)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   ra)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a7')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s1)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s9)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t0')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s5)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a3')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t4')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))
                                                   (@None
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a6')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s0)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s8)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   tp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s4)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a2)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t3')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   sp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s2)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (Z_to_bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   rcv))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s10)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t1')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s6)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a4')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t5')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))
                                                   F (ret_pc ra) fc'
                                                   (@None
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   m' (seg_rom psegsS)))
                                                   (and 
                                                   (frm0 fc')
                                                   (and
                                                   (and
                                                   (Z.le
                                                   (Z.opp
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))
                                                   rcv)
                                                   (Z.lt rcv
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))
                                                   (and
                                                   (@Forall Z
                                                   (fun b : Z =>
                                                   and 
                                                   (Z.le Z0 b)
                                                   (Z.lt b
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   dd)
                                                   (and
                                                   (Z.le 
                                                   (@zlength Z dd)
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))
                                                   (and
                                                   (munch
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z dict
                                                   (Z.add dict
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))))))
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z dlp
                                                   (Z.add dlp
                                                   (Zpos (xO (xO xH)))))
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z lo
                                                   (@bv_unsigned
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   sp)) 
                                                   (@nil (prod Z Z))))) m m')
                                                   (and 
                                                   (wmono psegsS m m')
                                                   (and 
                                                   (mem_inv psegsS m')
                                                   (and
                                                   (stk psegsS m' lo
                                                   (@bv_unsigned
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   sp))
                                                   (and
                                                   (rw_cells psegsS m' RERRNO
                                                   (@cons cell 
                                                   (C4 errv) 
                                                   (@nil cell)))
                                                   (and 
                                                   (@rauxv_ok rc m' ab)
                                                   (and
                                                   (rw_cells psegsS m' dict
                                                   (@cons cell
                                                   (CB
                                                   (Z.to_nat
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))
                                                   (@app
                                                   (bv (Npos (xO (xO (xO xH)))))
                                                   (to_bytes dd)
                                                   (@skipn
                                                   (bv (Npos (xO (xO (xO xH)))))
                                                   (@length Z dd) junk)))
                                                   (@nil cell)))
                                                   (and
                                                   (rw_cells psegsS m' dlp
                                                   (@cons cell
                                                   (C4
                                                   match
                                                   Z.eqb rcv Z_OK
                                                   return
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   with
                                                   | true =>
                                                   Z_to_bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   (@zlength Z dd)
                                                   | false => jl
                                                   end) 
                                                   (@nil cell)))
                                                   (ZiRepP.srep_inf m' L HA pv
                                                   z ist)))))))))))))))))))))))))))))
       end)
      (MS
         (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
            (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
               (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                           (@TEmpty
                              (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                           (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                              t6)
                           (@TEmpty
                              (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) a5)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t2)
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s7)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))
                  (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) gp)
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s3)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) dict))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s11)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))))
               (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) ra)
               (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) a7)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s1)
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s9)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))
                  (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t0)
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s5)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                           (Z.sub (is_mode ist)
                              (Zpos
                                 (xO
                                    (xO
                                       (xI
                                          (xO
                                             (xI
                                                (xI
                                                   (xO
                                                   (xO
                                                   (xI (xI (xI (xI (xI xH)))))))))))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t4)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))))
            (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
            (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
               (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) a6)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s8)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))
                  (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) tp)
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s4)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) dlp))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t3)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))))
               (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                     (Z.add
                        (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                           sp)
                        (Zneg (xO (xO (xO (xO (xO xH)))))))))
               (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s2)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                           (is_whave st')))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s10)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))
                  (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t1)
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s6)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                           (Zpos (xI (xI (xI (xI xH)))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t5)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))))))
         F
         match
           @bv_eqb (Npos (xO (xO (xO (xO (xO (xO xH)))))))
             (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_whave st'))
             (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) Z0)
           return bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
         with
         | true =>
             Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
               f_inflateGetDictionary_pb0
         | false =>
             Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
               f_inflateGetDictionary_p64
         end fc (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) m1
         (seg_rom psegsS)).
  Proof.
    intros st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl SR HP AUX m1 MI ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z PVR IBL DC D0 DIMG DIMA DLO DLC DL4 DLAB SPDL DLD DPV DLPV DFP st' WH32 SR0 S W h SQ SAt WRS S8 SLO SHI PV0 PV8 PVH MR AL ERRh EMD ESB EWB GS GW sb SBin SB0 SB1 SBR0 SBR1 SBR2 SBR3 SBR4 WBR PVB E ALW WIN WDWi EWH EWN WNH WLIVE' SC MUF WMF ST junk0 FR ZST ISTRM IMODE CWH CWN CWP B0 B1 H0.
    br_f_by B9 ltac:(land_ones_liaPa B9).
      destruct (WLIVE' H0) as (WNZ & WHL). destruct (WBR WNZ) as (WB1 & WB2).
      

      zstep. rewrite (zx32_small (is_wnext st')) by lia. zstep. zstep. zstep. zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (zext_sub32Pg (is_whave st' - is_wnext st')) by lia.
       
      assert (WC1 : MemRel.cells psegsS m1 W 1 1 (arr_len (is_window st')) (arr_get (is_window st'))).
      { pose proof SAt as (_ & _ & _ & _ & WCm & _).
        eapply ZRepLawsP.cells_agree_in with (lo := W) (len := arr_len (is_window st'));
          [exact (WCm WNZ)| intros x Hx; apply MUF; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]| lia| lia| lia| lia|].
        right. cbn. lia. }
      destruct (rw_cells_split_CBPg m1 dict (Z.to_nat 32768) (Z.to_nat (is_whave st' - is_wnext st')) junk ltac:(lia) DC) as (DC1 & DC2).
      assert (LJ : length junk = Z.to_nat 32768) by (destruct DC as [[[LJ _] _] _]; exact LJ). clear DC.
       
      assert (WSEP : W + arr_len (is_window st') <= dict \/ dict + 32768 <= W).
      { unfold ZRepP.ogrant_at, ZRepP.ogrant_at_hz in GW. destruct (is_window_blk ist) as [b|] eqn:EBk; [| exfalso; exact (WNZ GW)].
        eapply (apart_of_pointwisePg (fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks ist))); [lia| lia| | exact DFP].
        intros a Ha. apply (ZRepLawsP.grant_in L b W (arr_len (is_window st')) a); [exact GW| exact (ZiLawsP.in_inf_win ist b EBk)| exact Ha]. }
      assert (SSEP : S + 7176 <= dict \/ dict + 32768 <= S).
      { eapply (apart_of_pointwisePg (fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks ist))); [lia| lia| | exact DFP].
        intros a Ha. apply (ZRepLawsP.grant_in L (is_self_blk ist) S ZiRepP.IS_SIZE a);
          [exact GS| apply ZiLawsP.in_inf_self| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; exact Ha]. }
      pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
      eapply (memcpy_ZnPg _ m1) with (D := dict) (Sr := W + is_wnext st') (n := is_whave st' - is_wnext st')
        (src := to_bytes (arr_slice (is_window st') (is_wnext st') (is_whave st' - is_wnext st'))).
       
      1: lia_aPg. 1: lia_aPg. 1: lia_aPg. 1: lia_aPg. 1: lia_aPg.
      1: apply (cells1_bytes_atPg m1 W (arr_len (is_window st'))); [exact WC1| lia_aPg| lia_aPg| lia_aPg| lia_aPg| lia_aPg].
      1: unfold to_bytes, arr_slice; rewrite length_map, arr_slice_nat_lengthPg; reflexivity.
      1: exact DC1.
      1: lia_aPg.
      1: exact MI.
      intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m2 MU2 WM2 MI2 DCn SB2.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymPS.s_inflateGetDictionary + 0x94)%Z)))) with (Z_to_bv 64 (symaddr ((SymPS.s_inflateGetDictionary + 0x94)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
       
      tr_cellsPg CWH MU2 WM2. tr_cellsPg CWN MU2 WM2. tr_cellsPg CWP MU2 WM2. tr_cellsPg FR MU2 WM2. tr_cellsPg DLC MU2 WM2.
      tr_cellsPg DC2 MU2 WM2.
      eapply stk_transport_disjoint in ST; [| exact MU2| exact WM2| cbn [disjoint_from]; lia].
      assert (WC2 : MemRel.cells psegsS m2 W 1 1 (arr_len (is_window st')) (arr_get (is_window st'))).
      { eapply ZRepLawsP.cells_agree_in with (lo := W) (len := arr_len (is_window st'));
          [exact WC1| | | | | |]. 1: intros x Hx; apply MU2; rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]. 1: lia. 1: lia. 1: lia. 1: lia.
        right. cbn. lia. }
      clear WC1 MI.
      exact (getdict_b2b st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl SR HP AUX m1 ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z PVR IBL D0 DIMG DIMA DLO DL4 DLAB SPDL DLD DPV DLPV DFP st' WH32 SR0 S W h SQ SAt WRS S8 SLO SHI PV0 PV8 PVH MR AL ERRh EMD ESB EWB GS GW sb SBin SB0 SB1 SBR0 SBR1 SBR2 SBR3 SBR4 WBR PVB E ALW WIN WDWi EWH EWN WNH WLIVE' SC MUF WMF junk0 ZST ISTRM IMODE B0 B1 H0 B9 WNZ WHL WB1 WB2 DC1 LJ WSEP SSEP SPR t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m2 MU2 WM2 MI2 DCn SB2 CWH CWN CWP FR DLC DC2 ST WC2).
  Qed.

  Lemma getdict_b1 :
    forall (st :
        PState)
      (LB :
        list block)
      (L :
        forall _ : N, option block)
      (HA :
        forall _ : Z, option Z)
      (m :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))),
            option (bv (Npos (xO (xO (xO xH))))))
      (F :
        bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
      (fc :
        bv (Npos (xO (xO (xO (xO (xO xH)))))))
      (errv :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (ra :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (sp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (gp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (tp :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t0 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t1 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t2 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s0 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s1 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (a7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s2 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s7 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s8 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s9 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s10 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (s11 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t3 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t4 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t5 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (t6 :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (lo :
        Z)
      (ab :
        Z)
      (pv :
        Z)
      (dict :
        Z)
      (dlp :
        Z)
      (z :
        zstrm)
      (ist :
        inflate_state)
      (junk :
        list (bv (Npos (xO (xO (xO xH))))))
      (jl :
        bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
      (HP :
        @RHEAP rc st LB m)
      (AUX :
        @rauxv_ok rc m ab)
      (m1 :
        forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))),
            option (bv (Npos (xO (xO (xO xH))))))
      (MI :
        mem_inv psegsS m1)
      (ATL :
        Z.le (@ATOP rc) lo)
      (LOSP :
        Z.le
              (Z.add lo
                 (Zpos
                    (xO
                       (xO
                          (xO
                             (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))
              (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp))
      (SPAB :
        Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) ab)
      (AB :
        Z.le ab (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (SP16 :
        @eq Z
              (Z.modulo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zpos (xO (xO (xO (xO xH))))))
              Z0)
      (TP :
        @eq (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) tp
              (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP))
      (RAE :
        @eq Z
              (Z.modulo (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) ra)
                 (Zpos (xO xH)))
              Z0)
      (FRM :
        frm0 fc)
      (PVz :
        Z.lt Z0 pv)
      (PV8z :
        @eq Z (Z.modulo pv (Zpos (xO (xO (xO xH))))) Z0)
      (PVR :
        hide
              (rclient_range LB
                 (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) pv
                 ZSTRM_SIZE'))
      (IBL :
        forall (b : N) (blk : block) (_ : @In N b (inf_blks ist))
              (_ : @eq (option block) (L b) (@Some block blk)),
            @In block blk LB)
      (DC :
        rw_cells psegsS m1 dict
              (@cons cell
                 (CB
                    (Z.to_nat
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    junk)
                 (@nil cell)))
      (D0 :
        Z.lt Z0 dict)
      (DIMG :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    RERRNO)
                 (Z.le (Z.add RERRNO (Zpos (xO (xO xH)))) dict)))
      (DIMA :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    RAUXV_CELL)
                 (Z.le (Z.add RAUXV_CELL (Zpos (xO (xO (xO xH))))) dict)))
      (DLO :
        Z.le
              (Z.add dict
                 (Zpos
                    (xO
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
              lo)
      (DLC :
        rw_cells psegsS m1 dlp (@cons cell (C4 jl) (@nil cell)))
      (DL4 :
        @eq Z (Z.modulo dlp (Zpos (xO (xO xH)))) Z0)
      (DLAB :
        Z.le (Z.add dlp (Zpos (xO (xO xH)))) ab)
      (SPDL :
        Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) dlp)
      (DLD :
        hide
              (or (Z.le (Z.add dlp (Zpos (xO (xO xH)))) dict)
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    dlp)))
      (DPV :
        hide
              (or
                 (Z.le
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
                    pv)
                 (Z.le (Z.add pv ZSTRM_SIZE') dict)))
      (DLPV :
        hide
              (or (Z.le (Z.add dlp (Zpos (xO (xO xH)))) pv)
                 (Z.le (Z.add pv ZSTRM_SIZE') dlp)))
      (DFP :
        forall (a : Z) (_ : fp_blks L (inf_blks ist) a),
            not
              (and (Z.le dict a)
                 (Z.lt a
                    (Z.add dict
                       (Zpos
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))))
      (st' :
        inflate_state)
      (WH32 :
        Z.le (is_whave st')
              (Zpos
                 (xO
                    (xO
                       (xO
                          (xO
                             (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
      (SR0 :
        ZiRepP.srep_inf m L HA pv z ist)
      (S :
        Z)
      (W :
        Z)
      (h :
        Z)
      (WRS :
        wr_at psegsS m1 S
              (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
      (S8 :
        @eq Z (Z.modulo S (Zpos (xO (xO (xO xH))))) Z0)
      (SLO :
        and (Z.lt Z0 S)
              (or
                 (Z.le
                    (Z.add S
                       (Zpos
                          (xO
                             (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
                    (Zpos
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))
                 (Z.le
                    AddrPS.img_hi
                    S)))
      (SHI :
        Z.le
              (Z.add S
                 (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
              (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
      (PV0 :
        Z.lt Z0 pv)
      (PV8 :
        @eq Z (Z.modulo pv (Zpos (xO (xO (xO xH))))) Z0)
      (PVH :
        Z.le (Z.add pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO xH))))))
              (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))
      (MR :
        and
              (Z.le
                 (Zpos
                    (xO
                       (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))
                 (is_mode ist))
              (Z.le (is_mode ist)
                 (Zpos
                    (xI
                       (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH))))))))))))))))
      (AL :
        Z.le
              ATOP_MIN_lit
              (@ATOP rc))
      (ERRh :
        hide (rw_cells psegsS m RERRNO (@cons cell (C4 errv) (@nil cell))))
      (EMD :
        @eq Z (is_mode st') (is_mode ist))
      (ESB :
        @eq Prog.blk (is_self_blk st') (is_self_blk ist))
      (EWB :
        @eq (option Prog.blk) (is_window_blk st') (is_window_blk ist))
      (sb :
        block)
      (SB0 :
        Z.le (blk_addr sb) S)
      (SB1 :
        Z.le
              (Z.add S
                 (Zpos (xO (xO (xO (xI (xO (xO (xO (xO (xO (xO (xI (xI xH))))))))))))))
              (Z.add (blk_addr sb) (blk_size sb)))
      (SBR0 :
        Z.lt Z0 (blk_addr sb))
      (SBR1 :
        @eq Z (Z.modulo (blk_addr sb) (Zpos (xO (xO (xO (xO xH)))))) Z0)
      (SBR2 :
        Z.le Z0 (blk_size sb))
      (SBR3 :
        Z.le (Z.add (blk_addr sb) (blk_size sb)) (@ATOP rc))
      (SBR4 :
        hide
              (or
                 (Z.le (Z.add (blk_addr sb) (blk_size sb))
                    (Zpos
                       (xO
                          (xO
                             (xO
                                (xO
                                   (xO
                                      (xO
                                         (xO
                                            (xO
                                               (xO
                                                  (xO
                                                     (xO (xO (xO (xO (xO (xO xH))))))))))))))))))
                 (Z.le
                    AddrPS.img_hi
                    (blk_addr sb))))
      (WBR :
        forall _ : not (@eq Z W Z0),
            and (Z.le (Z.add W (@arr_len Z (is_window st'))) (@ATOP rc)) (Z.lt Z0 W))
      (PVB :
        hide
              (or (Z.le (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp) pv)
                 (Z.le (Z.add pv (Zpos (xO (xO (xO (xO (xI (xI xH)))))))) (@ATOP rc))))
      (E :
        @eq
              (prod
                 (prod
                    (prod
                       (prod
                          (prod
                             (prod
                                (prod
                                   (prod
                                      (prod
                                         (prod
                                            (prod
                                               (prod
                                                  (prod
                                                     (prod
                                                        (prod
                                                         (prod
                                                         (prod
                                                         (prod (prod (prod Z Z) Z) Z)
                                                         Z) Z) Z)
                                                        Z)
                                                     Z)
                                                  Z)
                                               Z)
                                            Z)
                                         (option Prog.blk))
                                      Z)
                                   Z)
                                codeptr)
                             codeptr)
                          Z)
                       Z)
                    Z)
                 Prog.blk)
              (InflateIeq.icoreq st') (InflateIeq.icoreq ist))
      (ALW :
        @eq Z (@arr_len Z (is_window st')) (@arr_len Z (is_window ist)))
      (WIN :
        forall (i : Z) (_ : and (Z.le Z0 i) (Z.lt i (is_whave ist))),
            @eq Z (@arr_get Z (is_window st') i) (@arr_get Z (is_window ist) i))
      (EWH :
        @eq Z (is_whave st') (is_whave ist))
      (EWN :
        @eq Z (is_wnext st') (is_wnext ist))
      (WNH :
        and (Z.le Z0 (is_wnext st')) (Z.le (is_wnext st') (is_whave st')))
      (WLIVE' :
        forall _ : not (@eq Z (is_whave st') Z0),
            and (not (@eq Z W Z0)) (Z.le (is_whave st') (@arr_len Z (is_window st'))))
      (SC :
        IS6P.is6_scalars m S (ISLayout.ISP pv W) (iset_head st' h))
      (MUF :
        munch
              (@cons (prod Z Z)
                 (@pair Z Z
                    (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                       (Zneg (xO (xO (xO (xO (xO xH)))))))
                    (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp))
                 (@nil (prod Z Z)))
              m m1)
      (WMF :
        wmono psegsS m m1)
      (ST :
        stk psegsS m1 lo
              (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zneg (xO (xO (xO (xO (xO xH))))))))
      (FR :
        rw_cells psegsS m1
              (Z.add (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH))))))) sp)
                 (Zneg (xO (xO (xO (xO (xO xH)))))))
              (@cons cell (C8 s2)
                 (@cons cell (C8 s1)
                    (@cons cell (C8 s0) (@cons cell (C8 ra) (@nil cell))))))
      (ZST :
        rw_cells psegsS m1 (Z.add pv (Zpos (xO (xO (xO (xI (xI xH)))))))
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S))
                 (@nil cell)))
      (ISTRM :
        rw_cells psegsS m1 S
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv))
                 (@nil cell)))
      (IMODE :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xO xH)))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_mode ist)))
                 (@nil cell)))
      (CWH :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xI (xI (xO (xO xH))))))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_whave st')))
                 (@nil cell)))
      (CWN :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xO (xO (xI (xO xH))))))))
              (@cons cell
                 (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_wnext st')))
                 (@nil cell)))
      (CWP :
        rw_cells psegsS m1 (Z.add S (Zpos (xO (xO (xO (xI (xI (xO xH))))))))
              (@cons cell (C8 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) W))
                 (@nil cell)))
      (B0 :
        Z.le
              (Zpos
                 (xO (xO (xI (xO (xI (xI (xO (xO (xI (xI (xI (xI (xI xH))))))))))))))
              (is_mode ist))
      (B1 :
        Z.le (is_mode ist)
              (Zpos
                 (xI (xI (xO (xO (xI (xO (xI (xO (xI (xI (xI (xI (xI xH)))))))))))))))
      (H0 :
        @eq Z (is_whave st') Z0),
    evt psegsS
      (fun ms' : machine_state =>
       match InflateApi2.inflateGetDictionary_m ist return Prop with
       | @pair _ _ rcv dd =>
           @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
             (fun t0' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
              @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                (fun t1' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                 @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                   (fun t2' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                    @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                      (fun a1 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                       @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                         (fun a2 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                          @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                            (fun
                               a3' : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) =>
                             @ex (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                               (fun
                                  a4' : bv
                                          (Npos
                                             (xO (xO (xO (xO (xO (xO xH))))))) =>
                                @ex
                                  (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                                  (fun
                                     a5' : bv
                                             (Npos
                                                (xO (xO (xO (xO (xO (xO xH))))))) =>
                                   @ex
                                     (bv
                                        (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                                     (fun
                                        a6' : bv
                                                (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                      @ex
                                        (bv
                                           (Npos
                                              (xO (xO (xO (xO (xO (xO xH))))))))
                                        (fun
                                           a7' : bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                         @ex
                                           (bv
                                              (Npos
                                                 (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                           (fun
                                              t3' : 
                                               bv
                                                 (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                            @ex
                                              (bv
                                                 (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                              (fun
                                                 t4' : 
                                                  bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                               @ex
                                                 (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                 (fun
                                                   t5' : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                                  @ex
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (fun
                                                   t6' : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))) =>
                                                   @ex
                                                   (bv
                                                   (Npos
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   (fun
                                                   fc' : 
                                                   bv
                                                   (Npos
                                                   (xO (xO (xO (xO (xO xH)))))) =>
                                                   @ex
                                                   (forall
                                                   _ : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))),
                                                   option
                                                   (bv (Npos (xO (xO (xO xH))))))
                                                   (fun
                                                   m' : 
                                                   forall
                                                   _ : 
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))),
                                                   option
                                                   (bv (Npos (xO (xO (xO xH))))) =>
                                                   and
                                                   (@eq machine_state ms'
                                                   (MS
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t6')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a5')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t2')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s7)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   gp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s3)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a1)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s11)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   ra)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a7')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s1)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s9)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t0')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s5)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a3')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t4')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))
                                                   (@None
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a6')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s0)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s8)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   tp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s4)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a2)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t3')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   sp)
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s2)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (Z_to_bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   rcv))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s10)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t1')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   s6)
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   a4')
                                                   (@TNode
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   (@Some
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))
                                                   t5')
                                                   (@TEmpty
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))
                                                   F (ret_pc ra) fc'
                                                   (@None
                                                   (bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))
                                                   m' (seg_rom psegsS)))
                                                   (and 
                                                   (frm0 fc')
                                                   (and
                                                   (and
                                                   (Z.le
                                                   (Z.opp
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))))))))))))))))))
                                                   rcv)
                                                   (Z.lt rcv
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))))))))))))))))))))))
                                                   (and
                                                   (@Forall Z
                                                   (fun b : Z =>
                                                   and 
                                                   (Z.le Z0 b)
                                                   (Z.lt b
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))
                                                   dd)
                                                   (and
                                                   (Z.le 
                                                   (@zlength Z dd)
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))
                                                   (and
                                                   (munch
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z dict
                                                   (Z.add dict
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH))))))))))))))))))
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z dlp
                                                   (Z.add dlp
                                                   (Zpos (xO (xO xH)))))
                                                   (@cons 
                                                   (prod Z Z)
                                                   (@pair Z Z lo
                                                   (@bv_unsigned
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   sp)) 
                                                   (@nil (prod Z Z))))) m m')
                                                   (and 
                                                   (wmono psegsS m m')
                                                   (and 
                                                   (mem_inv psegsS m')
                                                   (and
                                                   (stk psegsS m' lo
                                                   (@bv_unsigned
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   sp))
                                                   (and
                                                   (rw_cells psegsS m' RERRNO
                                                   (@cons cell 
                                                   (C4 errv) 
                                                   (@nil cell)))
                                                   (and 
                                                   (@rauxv_ok rc m' ab)
                                                   (and
                                                   (rw_cells psegsS m' dict
                                                   (@cons cell
                                                   (CB
                                                   (Z.to_nat
                                                   (Zpos
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))))))))))))
                                                   (@app
                                                   (bv (Npos (xO (xO (xO xH)))))
                                                   (to_bytes dd)
                                                   (@skipn
                                                   (bv (Npos (xO (xO (xO xH)))))
                                                   (@length Z dd) junk)))
                                                   (@nil cell)))
                                                   (and
                                                   (rw_cells psegsS m' dlp
                                                   (@cons cell
                                                   (C4
                                                   match
                                                   Z.eqb rcv Z_OK
                                                   return
                                                   bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   with
                                                   | true =>
                                                   Z_to_bv
                                                   (Npos
                                                   (xO
                                                   (xO (xO (xO (xO (xO xH)))))))
                                                   (@zlength Z dd)
                                                   | false => jl
                                                   end) 
                                                   (@nil cell)))
                                                   (ZiRepP.srep_inf m' L HA pv
                                                   z ist)))))))))))))))))))))))))))))
       end)
      (MS
         (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
            (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
               (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                           (@TEmpty
                              (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                           (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                              t6)
                           (@TEmpty
                              (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) a5)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t2)
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s7)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))
                  (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) gp)
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s3)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) dict))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s11)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))))
               (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) ra)
               (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) a7)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s1)
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s9)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))
                  (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t0)
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s5)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                           (Z.sub (is_mode ist)
                              (Zpos
                                 (xO
                                    (xO
                                       (xI
                                          (xO
                                             (xI
                                                (xI
                                                   (xO
                                                   (xO
                                                   (xI (xI (xI (xI (xI xH)))))))))))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t4)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))))
            (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
            (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
               (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) a6)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s8)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))
                  (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) tp)
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s4)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) dlp))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t3)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))))
               (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                     (Z.add
                        (@bv_unsigned (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                           sp)
                        (Zneg (xO (xO (xO (xO (xO xH)))))))))
               (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s2)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                           (is_whave st')))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s10)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))))
                  (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t1)
                  (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) s6)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))
                     (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
                           (Zpos (xI (xI (xI (xI xH)))))))
                     (@TNode (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
                        (@Some (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) t5)
                        (@TEmpty (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))))))))
         F
         match
           @bv_eqb (Npos (xO (xO (xO (xO (xO (xO xH)))))))
             (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (is_whave st'))
             (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) Z0)
           return bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
         with
         | true =>
             Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
               f_inflateGetDictionary_pb0
         | false =>
             Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))
               f_inflateGetDictionary_p64
         end fc (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) m1
         (seg_rom psegsS)).
  Proof.
    intros st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl HP AUX m1 MI ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z PVR IBL DC D0 DIMG DIMA DLO DLC DL4 DLAB SPDL DLD DPV DLPV DFP st' WH32 SR0 S W h WRS S8 SLO SHI PV0 PV8 PVH MR AL ERRh EMD ESB EWB sb SB0 SB1 SBR0 SBR1 SBR2 SBR3 SBR4 WBR PVB E ALW WIN EWH EWN WNH WLIVE' SC MUF WMF ST FR ZST ISTRM IMODE CWH CWN CWP B0 B1 H0.
    br_t_by B9 ltac:(land_ones_liaPa B9).
       
      zstep. zstep. bf B14.
      zstep. rewrite (Stdio_pure.sx32_small (is_whave st')) by lia.
      hide_hPg MUF. hide_hPg WMF.
      pose proof (munch_refl [(dlp, dlp + 4)] m1) as MU4. pose proof (wmono_refl psegsS m1) as WM4.
      zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
      apply evt_done.
      match goal with |- context [MS _ _ _ _ None ?mm (seg_rom psegsS) = _] => set (mf := mm) in * end.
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
      assert (WMALL : wmono psegsS m mf) by (eapply wmono_trans; [exact WMF| exact WM4]).
      do 16 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; lia|].
      split; [constructor|]. split; [unfold zlength; cbn [length]; lia|].
      split; [exact MUALL|]. split; [exact WMALL|]. split; [assumption|]. split; [assumption|].
      split.
      { eapply rw_cells_transport; [exact ERRh| exact MUALL| exact WMALL| cbn [disjoint_from]; simpl_sizes; unfold hide in DIMG; unfold RERRNO in *; lia]. }
      split.
      { unfold hide in DIMA. eapply rauxv_ok_frame; [exact AUX| exact MUALL| exact WMALL|].
        unfold RAUXV_CELL in *. constructor; [cbn [fst snd]; lia_aPg| constructor; [cbn [fst snd]; lia_aPg| constructor; [cbn [fst snd]; lia_aPg| constructor]]]. }
      split; [cbn [to_bytes map app length skipn]; exact DC|].
      split; [rewrite Z.eqb_refl; cbv iota; rewrite H0 in DLC; exact DLC|].
      eapply ZiLawsP.srep_inf_frame_ok; [exact SR0|].
      intros a [Ha|Ha].
      + unfold fp_strm, DslZlib.SIZEOF_z_stream in Ha. cbn in Ha.
        apply MUALL. rewrite wa_unsigned by lia. cbn [outside]. unfold hide in DPV, DLPV, PVB. change ZSTRM_SIZE' with 112 in DPV, DLPV. first [ solve [ clear - Ha DPV DLPV PVB ATL LOSP; lia ] | lia_aPg ].
      + destruct Ha as (b & blk & Hb & Lb & Ha).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (IBL b blk Hb Lb)) as (BR0 & BR1 & BR2 & BR3 & BR4).
        apply MUALL. rewrite wa_unsigned by lia. cbn [outside].
        pose proof (DFP a (ex_intro _ b (ex_intro _ blk (conj Hb (conj Lb Ha))))) as DA.
        first [ solve [ clear - DA BR0 BR1 BR2 BR3 BR4 ATL LOSP SPDL; lia ] | lia_aPg ].
  Qed.

  Theorem getdict_P : inflateGetDictionary_stmtP ZiRepP.srep_inf.
  Proof using rc.
    unfold inflateGetDictionary_stmtP. intros until jl. intros PRE DC D0 DIMG DIMA DLO DLC DL4 DLAB SPDL DLD DPV DLPV DFP WH32.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (ZiApiKitP.srep_inf_openP _ _ _ _ _ _ SR) as (st' & S & W & h & SQ & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    apply ZiEndWalkPProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkPProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR. unfold ZI_STACK_P in LOSP.
    assert (ERRh : hide (rw_cells psegsS m RERRNO [C4 errv])) by exact ERR. clear ERR.
     
    destruct (ZiUpdP.seq_core3Pu ist st' SQ) as (EMD & ESB & EWB).
    pose proof SAt as (_ & _ & _ & _ & _ & _ & (GS & GW) & _). rewrite ESB in GS. rewrite EWB in GW.
    destruct (ZiUpdP.struct_blkPu L LB ist S GS IBL) as (sb & SBin & SB0 & SB1). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SB1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (SBR0 & SBR1 & SBR2 & SBR3 & SBR4).
    assert (WBR : W <> 0 -> W + arr_len (is_window st') <= ATOP /\ 0 < W).
    { intros WNZ. destruct (ZiUpdP.window_blkPu L LB ist W _ GW WNZ IBL) as (wb & WBin & WB0 & WB1).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ wb HP WBin) as (WR0 & WR1 & WR2 & WR3 & WR4).
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & WP & _)). destruct (WP WNZ) as (_ & _ & WLO & _).
      first [ solve [ clear - WB0 WB1 WR0 WR1 WR2 WR3 WR4 WLO WNZ AL; lia ] | lia_aPg ]. }
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP PVR) as PVB. change ZSTRM_SIZE' with 112 in PVB.
     
    pose proof SQ as (E & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ALW & _ & _ & _ & WIN & WDWi & _).
    assert (EWH : is_whave st' = is_whave ist) by (unfold InflateIeq.icoreq in E; injection E; intros; assumption).
    assert (EWN : is_wnext st' = is_wnext ist) by (unfold InflateIeq.icoreq in E; injection E; intros; assumption).
    destruct (wdw_winPg ist WDWi) as (WNH & WLIVE).
    assert (WLIVE' : is_whave st' <> 0 -> W <> 0 /\ is_whave st' <= arr_len (is_window st')).
    { intros HZ. rewrite EWH in HZ. destruct (WLIVE HZ) as (BN & HL). split.
      - intros W0. pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & WE0 & _)).
        apply BN. rewrite <- EWB. apply (proj1 WE0). exact W0.
      - rewrite EWH, ALW. exact HL. }
    rewrite <- EWH, <- EWN in WNH. rewrite <- EWH in WH32.
     
    pose proof SAt as (_ & _ & SC & _).
    pose proof (IS6P.is6_whave _ _ _ _ SC) as CWH0. pose proof (IS6P.is6_wnext _ _ _ _ SC) as CWN0.
    pose proof (IS6P.is6_window _ _ _ _ SC) as CWP0.
    cbn [is_whave is_wnext iset_head ISLayout.q_window] in CWH0, CWN0, CWP0.
    assert (CWH : rw_cells psegsS m (S + 76) [C4 (Z_to_bv 64 (is_whave st'))]) by (eapply ZiUpdP.cell_rw_C4Pu; [exact CWH0| exact WRS| lia| lia]).
    assert (CWN : rw_cells psegsS m (S + 80) [C4 (Z_to_bv 64 (is_wnext st'))]) by (eapply ZiUpdP.cell_rw_C4Pu; [exact CWN0| exact WRS| lia| lia]).
    assert (CWP : rw_cells psegsS m (S + 88) [C8 (Z_to_bv 64 W)]) by (eapply ZiUpdP.cell_rw_C8Pu; [exact CWP0| exact WRS| lia| lia]).
    clear CWH0 CWN0 CWP0.
     
    clear ZOP. hide_hPg ZST. hide_hPg ISTRM. hide_hPg IMODE. hide_hPg CWH. hide_hPg CWN. hide_hPg CWP.
     
    hide_hPg PVR. hide_hPg DLD. hide_hPg DPV. hide_hPg DLPV. hide_hPg DIMG. hide_hPg DIMA. hide_hPg SBR4. clear WLIVE.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MUF. pose proof (wmono_refl psegsS m) as WMF.
     
    zstep. zstep. zstep. bf B0.
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    clear ZZA ZZF.
     
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    unfold hide in ZST, ISTRM, IMODE, CWH, CWN, CWP.
    tr_cellsPg ZST MUF WMF. tr_cellsPg ISTRM MUF WMF. tr_cellsPg IMODE MUF WMF.
    tr_cellsPg CWH MUF WMF. tr_cellsPg CWN MUF WMF. tr_cellsPg CWP MUF WMF.
    hide_hPg PVB.
     
    zstep. zstep. bf B4.
    zstep. zstep. bf B6.
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkPProof.swrap_mode_e (is_mode ist)) by lia. rewrite (ZiEndWalkPProof.mode_ltu_e (is_mode ist)) by lia. bf B7.
     
    zstep. bf B8.
    zstep. rewrite (Stdio_pure.sx32_small (is_whave st')) by lia.
    zstep.
    destruct (Z.eq_dec (is_whave st') 0) as [H0|H0].
    - exact (getdict_b1 st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl HP AUX m1 MI ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z PVR IBL DC D0 DIMG DIMA DLO DLC DL4 DLAB SPDL DLD DPV DLPV DFP st' WH32 SR0 S W h WRS S8 SLO SHI PV0 PV8 PVH MR AL ERRh EMD ESB EWB sb SB0 SB1 SBR0 SBR1 SBR2 SBR3 SBR4 WBR PVB E ALW WIN EWH EWN WNH WLIVE' SC MUF WMF ST FR ZST ISTRM IMODE CWH CWN CWP B0 B1 H0).
    - exact (getdict_b2 st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo ab pv dict dlp z ist junk jl SR HP AUX m1 MI ATL LOSP SPAB AB SP16 TP RAE FRM PVz PV8z PVR IBL DC D0 DIMG DIMA DLO DLC DL4 DLAB SPDL DLD DPV DLPV DFP st' WH32 SR0 S W h SQ SAt WRS S8 SLO SHI PV0 PV8 PVH MR AL ERRh EMD ESB EWB GS GW sb SBin SB0 SB1 SBR0 SBR1 SBR2 SBR3 SBR4 WBR PVB E ALW WIN WDWi EWH EWN WNH WLIVE' SC MUF WMF ST junk0 FR ZST ISTRM IMODE CWH CWN CWP B0 B1 H0).
  Qed.
End GetDictP.
