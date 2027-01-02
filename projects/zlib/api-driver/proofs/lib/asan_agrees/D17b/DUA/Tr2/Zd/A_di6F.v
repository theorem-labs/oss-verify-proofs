(* reloc14 257e370ca6994face2d6f60e1b784d63 *)
(*              (ASan deflate): the walks of DUA/Zd/A_diStmt's deflateInit2_ failure pieces: adiA_fail (pending_buf
   stored, one of the four buffers NULL: status FINISH, msg := ERR_MSG(Z_MEM_ERROR), on to deflateEnd) and adiA_fret
   (back from deflateEnd: Z_MEM_ERROR). TAIL is the failure block at + 0x5ec, reached from whichever check meets the
   first NULL. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (* addr! for the relabelled values *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dkitF A_deStmt A_diStmt A_dikitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABytes.   (* rw_cells_app: the state's split / join *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(* speed (    ):      's disjunction-pruning lia (Lib/RunConst already Requires Lib/LiaTuning) *)
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.dlia.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
(* speed (    ): the state's big payload offsets / sizes as constants (convertible to the literals) *)
#[local] Definition o5888 : nat := 5888.
#[local] Definition n2804 : nat := 2804.
#[local] Definition n2880 : nat := 2880.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_new E X B k := match goal with |- context [Z.shiftr ?a 3 + 2147450880] => sh_atx E X B a k end.
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
(* every hypothesis but K, and the goal (K stays folded during the walk: speed) *)
Local Ltac unfold_noK c K :=
  repeat match goal with H : context [c] |- _ => tryif constr_eq H K then fail else unfold c in H end;
  try unfold c.

(* speed (    ; as A_di5F         ): a store's mem_after_store runs cbn on the unary cell sizes of the fact it writes and
   of every fact it moves; the state's blobs (CB 2804 + CB 2880) cost 13-16 s per store. The walk keeps the state in
   three parts (S .. S + 204, the blobs S + 204 .. S + 5888 that no step touches, hidden, S + 5888 .. S + 5968),
   carries the blobs once to the current memory over a munch / wmono pair, and joins the parts. The split is a
   change to (c1 ++ c2): the kernel checks it by computing app. *)
Local Ltac st_split H k H1 H2 :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?cs =>
    let c1 := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let c2 := eval cbv beta iota delta [skipn] in (skipn k cs) in
    change (rw_cells sg mm A (c1 ++ c2)) in H;
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app sg mm A c1 c2)) in H;
    destruct H as [H1 H2]
  end.
Local Ltac rebase H v :=
  lazymatch type of H with rw_cells _ _ ?A _ =>
    replace A with v in H by (rewrite <- ?Z.add_assoc; f_equal; reflexivity)
  end.
Local Ltac st_join H1 H2 H :=
  lazymatch type of H1 with rw_cells ?sg ?mm ?A ?c1 =>
  lazymatch type of H2 with rw_cells _ _ ?A2 ?c2 =>
    replace A2 with (A + Z.of_nat (cells_size c1)) in H2 by (rewrite <- ?Z.add_assoc; f_equal; reflexivity);
    pose proof (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app sg mm A c1 c2) (conj H1 H2))
      as H;
    clear H1 H2
  end end.
Local Ltac hide H := let T := type of H in change (id T) in H.
(* a hidden fact H (about the walk's first memory) carried to the current memory over MU / WM; n = its size *)
(* the same for a hidden u8ro fact (no wmono needed) *)
Local Ltac recarry_u8 H n MU :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of H with id (u8ro _ ?m0 ?A ?bs) =>
  lazymatch type of MU with munch ?W _ _ =>
    let D := fresh "D" in
    assert (D : disjoint_from W A (Z.of_nat (length bs)))
      by (change (Z.of_nat (length bs)) with n; cbn [disjoint_from]; repeat split; try exact I; lia);
    let H' := fresh "R" in
    pose proof (u8ro_transport psegs W m0 mm A bs H MU D) as H';
    clear H D; rename H' into H
  end end end.
Local Ltac recarry H n MU WM :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of H with id (rw_cells _ ?m0 ?A ?cs) =>
  lazymatch type of MU with munch ?W _ _ =>
    let D := fresh "D" in
    assert (D : disjoint_from W A (Z.of_nat (cells_size cs)))
      by (change (Z.of_nat (cells_size cs)) with n; cbn [disjoint_from]; repeat split; try exact I; lia);
    let H' := fresh "R" in
    pose proof (rw_cells_transport psegs W m0 mm A cs H MU WM D) as H';
    clear H D; rename H' into H
  end end end.
(* the parts' payload literals kept small during the walk (speed): every store's `rewrite .. in *`, `remember`
   and transport walk them; the cells are changed to forms convertible to the statement's *)
Local Ltac shrink_parts SB2 SB3 :=
  lazymatch type of SB3 with context [sl ?b _ _] =>
    try change (sl b 5888 8) with (sl b o5888 8) in SB3;
    try change (sl b 5896 4) with (sl b (o5888 + 8) 4) in SB3;
    try change (sl b 5900 4) with (sl b (o5888 + 12) 4) in SB3;
    try change (sl b 5904 4) with (sl b (o5888 + 16) 4) in SB3;
    try change (sl b 5908 44) with (sl b (o5888 + 20) 44) in SB3;
    try change (sl b 5952 8) with (sl b (o5888 + 64) 8) in SB3;
    try change (sl b 5960 8) with (sl b (o5888 + 72) 8) in SB3;
    try change (CB 2804 (sl b 204 2804)) with (CB n2804 (sl b 204 n2804)) in SB2;
    try change (CB 2880 (sl b 3008 2880)) with (CB n2880 (sl b (204 + n2804) n2880)) in SB2
  end.

Lemma zx32_lbs : forall ml, 1 <= ml <= 9 -> zx32 (Z_to_bv 64 (1 ≪ (ml + 6))) = Z_to_bv 64 (Z.shiftl 1 (ml + 6)).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma pbs_val : forall ml, 1 <= ml <= 9 -> (1 ≪ (ml + 6) mod 18446744073709551616) ≪ 2 = Z.shiftl 1 (ml + 6) * 4.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma adiA_fail_ok : adiA_fail.
Proof.
  unfold adiA_fail.
  intros RNG F fc sp lo pv S Q m zah zfh opq wr w9 ml strat lv W P H B emsg body
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31
    GEO FP SGEO SFP ST MI RT FR ZS SZP SB SZS GOTE ZM EMR ZE RZE MLR WR PR HR BR NUL K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SGEO as (S0 & S8 & SM & SA & PS & SI).
  destruct SFP as (RS & RSS).
  unfold_noK A_DI_RA_B K. unfold_noK A_DI_RA_E K. unfold_noK A_DE K. unfold_noK DI_SIZE K. unfold_noK adiA_bframe K. unfold_noK adiA_frame K. unfold_noK adi_strm K. unfold_noK adi_s4 K. unfold_noK adi_s5 K. unfold_noK adi_x K.   (* K stays folded (speed) *)
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  st_split SB 28%nat SB1 SBr. st_split SBr 2%nat SB2 SB3. rebase SB2 (S + 204). rebase SB3 (S + 5888). shrink_parts SB2 SB3. hide SB2.   (* speed, see st_split *)
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS, ZE. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  change (nshz (AddrA.d_z_errmsg + 48) 8) with 1%nat in ZE.
  change (shadow_of (AddrA.d_z_errmsg + 48)) with (addr! (shadow_of (AddrA.d_z_errmsg + 48))) in ZE, RZE. change (AddrA.d_z_errmsg + 48) with (addr! (AddrA.d_z_errmsg + 48)) in ZM.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN1 : Z.of_nat (length (repeat (Z_to_bv 8 0) 1)) = 1) by reflexivity.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVS SVS S (S + 120) 15. sh_atx ESVS SVS S (S + 5896) 737. sh_atx ESVP SVP pv (pv + 48) 6.
  pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 32); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  hide PVM. hide PVA.   (* speed (    ): the state stores need only SA / PS / SM; unhidden for the strm store *)
  (* speed (    ): no step before TAIL reads the strm cells ZS or pv's shadow SZP; they ride hidden and are carried
     once at TAIL's start over MU3, whose windows are exactly the state stores before TAIL *)
  pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 32)] m) as MU3. hide ZS. hide SZP.
  (* add a2,s2,16 ; srl ; add ; lbu shadow(S + 16) ; bnez ; mv a1,a0 ; sd a0 -> pending_buf *)
  zstep. zstep. zstep. sh_new ESVS SVS S 2. sh_rd SZS 2. zstep. zstep. if_false. zstep. zstep.
  (* lb a2,0(s8) = shadow(S + 5896) ; ld a0 = strm ; ld a3 = strategy ; ld a4 = level ; bnez a2 *)
  sh_rd SZS 737. zstep. sx0. zstep. zstep. zstep. zstep. if_false.
  (* add a2,s2,24 ; srl ; add ; lbu shadow(S + 24) ; bnez ; lwu a5 = lit_bufsize ; sll a6,a5,2 ; sd a6 -> pending_buf_size *)
  zstep. zstep. zstep. sh_new ESVS SVS S 3. sh_rd SZS 3. zstep. zstep. if_false.
  zstep. rewrite (zx32_lbs _ MLR). zstep. zstep.
  (* TAIL: the failure block at + 0x5ec *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a2' a5' a6' : word,
      evtF psegs RNG Q
        (MS (mkR y1 (Z_to_bv 64 (sp - 176)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 pv) (Z_to_bv 64 B) a2' (Z_to_bv 64 strat)
                 (Z_to_bv 64 lv) a5' a6' y17 (Z_to_bv 64 S) (Z_to_bv 64 (SVS + 15)) y20 (Z_to_bv 64 (S + 96))
                 (Z_to_bv 64 (S + 112)) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 (SVS + 737)) (Z_to_bv 64 (S + 5896))
                 (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 6)) y28 y29 y30 y31)
            F (Z_to_bv 64 (AddrA.f_deflateInit2_ + 0x5ec)) fc None M0 (seg_rom psegs)))
  end.
  { intros a2' a5' a6'.
    recarry ZS 40 MU3 WM. recarry_u8 SZP 14 MU3. clear MU3.
    (* ld a1,16(sp) ; lb shadow(S + 8) ; bnez *)
    zstep. unfold shadow_of, SHB. sh_new ESVS SVS S 1. sh_rd SZS 1. zstep. sx0. zstep. if_false.
    (* auipc a1 ; ld a2 = &z_errmsg (GOT) ; li a1,666 ; ld a3,24(sp) = S + 8 ; sw a1 -> status *)
    zstep. zstep. zstep. zstep. zstep.
    (* add a1,a2,48 ; srl a3 ; add a3,a3,s10 ; lbu shadow(z_errmsg + 48) ; bnez *)
    zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (RDE : ov_read_bytes psegs mm (wa (addr! (shadow_of (AddrA.d_z_errmsg + 48)))) 1 = Some [Z_to_bv 8 0])
        by (unfold u8ro in ZE; pose proof (bytes_at_read psegs mm (addr! (shadow_of (AddrA.d_z_errmsg + 48))) _ 0 1 ZE ltac:(lia) ltac:(cbn; lia)) as R;
            rewrite Z.add_0_r in R; exact R)
    end.
    zstep. zstep. if_false.
    (* lbu a1,0(s11) = shadow(pv + 48) ; bnez ; ld a1,48(a2) = z_errmsg[6] ; sd a1 -> strm->msg ; jal deflateEnd *)
    unfold id in PVM, PVA. hide SA. hide SM.   (* the strm store's transports need PVA / PS / PVM only *)
    sh_rd SZP 6. zstep. zstep. if_false. zstep. zstep. zstep.
    unfold id in SA, SM.
    sh_back ESVS SVS S (S + 120) 15. sh_back ESVS SVS S (S + 5896) 737. sh_back ESVP SVP pv (pv + 48) 6.
    recarry SB2 5684 MU WM. st_join SB2 SB3 SB23. st_join SB1 SB23 SB.   (* the state whole again *)
    rewrite (pbs_val _ MLR) in SB.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SZP1 : shz0 psegs mm pv 112)
        by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
            change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
      assert (SZS1 : shz0 psegs mm S 5968)
        by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
            change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
      assert (RT1 : rt_cellsA mm)
        by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
            intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; dlia_l)
    end.
    try unfold A_DI_RA_B in K. try unfold A_DI_RA_E in K. try unfold A_DE in K. try unfold DI_SIZE in K. try unfold adiA_bframe in K. try unfold adiA_frame in K. try unfold adi_strm in K. try unfold adi_s4 in K. try unfold adi_s5 in K. try unfold adi_x in K. try unfold shadow_of in K. try unfold SHB in K. let E := fresh "E" in pose proof ESVP as E; unfold id in E; try rewrite <- E in K; clear E. let E := fresh "E" in pose proof ESVS as E; unfold id in E; try rewrite <- E in K; clear E.   (* K as before *)
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1 | exact SB
              | exact SZS1]. }
  (* the four checks; the first NULL jumps to + 0x5ec *)
  destruct (Z.eq_dec W 0) as [W0|W0].
  - (* ld a2,32(sp) ; lbu shadow(S + 96) ; bnez ; ld a2 = window ; beqz (taken) *)
    subst W. zstep. unfold shadow_of, SHB. sh_new ESVS SVS S 12. sh_rd SZS 12. zstep. zstep. if_false.
    zstep. zstep. if_true. apply TAIL.
  - zstep. unfold shadow_of, SHB. sh_new ESVS SVS S 12. sh_rd SZS 12. zstep. zstep. if_false.
    zstep. zstep. brF_f K0. clear K0.
    destruct (Z.eq_dec P 0) as [P0|P0].
    + (* ld a2,8(sp) ; lbu shadow(S + 112) ; bnez ; ld a2 = prev ; beqz (taken) *)
      subst P. zstep. unfold shadow_of, SHB. sh_new ESVS SVS S 14. sh_rd SZS 14. zstep. zstep. if_false.
      zstep. zstep. if_true. apply TAIL.
    + zstep. unfold shadow_of, SHB. sh_new ESVS SVS S 14. sh_rd SZS 14. zstep. zstep. if_false.
      zstep. zstep. brF_f K1. clear K1.
      destruct (Z.eq_dec H 0) as [H0|H0].
      * (* lbu a2,0(s3) = shadow(S + 120) ; bnez ; ld a2,56(sp) ; ld a2 = head ; beqz (taken) *)
        subst H. sh_rd SZS 15. zstep. zstep. if_false. zstep. zstep. zstep. if_true. apply TAIL.
      * sh_rd SZS 15. zstep. zstep. if_false. zstep. zstep. zstep. brF_f K2. clear K2.
        (* beqz a1: pending_buf is the NULL one *)
        assert (B0 : B = 0) by (destruct NUL as [?|[?|[?|?]]]; [contradiction | contradiction | contradiction | assumption]).
        subst B. zstep. if_true. apply TAIL.
Qed.

Lemma adiA_fret_ok : adiA_fret.
Proof.
  unfold adiA_fret.
  intros RNG F fc sp lo pv Q m v0 v8 v16 v24 v32 v40 v48 v56 v64 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_DI_RA_E, adiA_frame in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* li a0,-4 ; the 13 restores ; add sp,176 ; ret *)
  zstep. do 14 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 176)] => replace (a + 176) with sp by lia end.
  apply K; exact ST.
Qed.

End Walk.
