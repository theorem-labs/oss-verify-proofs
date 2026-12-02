(*              (ASan deflate): the walks of DUA/Zd/A_diStmt's deflateInit2_ pieces adiA_w (window stored, on to
   prev's zalloc) and adiA_p (prev stored, on to head's zalloc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dkitF A_diStmt A_dikitF.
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

Section Walk.
Context {rc : runConstT}.

Lemma adiA_w_ok : adiA_w.
Proof.
  unfold adiA_w.
  intros RNG F fc sp lo pv S Q m zah zfh opq wr w9 ml strat lv W body j8 j32
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y28 y29 y30 y31
    GEO FP SGEO SFP ST MI RT FR ZS SZP SB SZS ZA ZA2 ZO W9R MLR WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SGEO as (S0 & S8 & SM & SA & PS & SI).
  destruct SFP as (RS & RSS).
  unfold_noK A_DI_RA_W K. unfold_noK A_DI_RA_P K. unfold_noK DI_SIZE K. unfold_noK adiA_frame K. unfold_noK adi_strm K. unfold_noK adi_s1 K. unfold_noK adi_s2 K. unfold_noK adi_x K.   (* K stays folded (speed) *)
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  st_split SB 28%nat SB1 SBr. st_split SBr 2%nat SB2 SB3. rebase SB2 (S + 204). rebase SB3 (S + 5888). shrink_parts SB2 SB3. hide SB2.   (* speed, see st_split *)
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, FR |- *. unfold SHB in SZP, SZS, RPVS, RSS, FR |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 48) 6.
  sh_atx ESVS SVS S (S + 80) 10.
  pose proof (munch_refl [(sp - 176, sp); (S + 96, S + 104)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  hide PVM. hide PVA.   (* speed (    ): the state store needs only SA / PS / SM *)
  (* add s5,s2,96 ; srl a1,s5,3 ; add a2,a1,s10 ; lbu shadow(S + 96) ; bnez ; sd a0 -> window *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false. zstep.
  (* lbu a0,0(s3) ; bnez ; lbu a0,0(s8) ; bnez ; sd a2,32(sp) ; lb a1,0(s9) = shadow(S + 80) ; ld a3 = zalloc ;
     ld a0 = opaque ; bnez a1 ; lw a1,80(s2) = w_size ; li a2,2 ; jalr a3 *)
  sh_rd SZP 8. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. unfold id in PVA. zstep.
  sh_rd SZS 10. zstep. sx0. zstep. zstep. zstep. if_false.
  zstep. rewrite (sx32_small (Z.shiftl 1 w9)) by (apply shl1_range; lia). zstep. zstep. rewrite ret_pc_even by lia.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 48) 6.
  sh_back ESVS SVS S (S + 80) 10.
  replace (SVS + 12) with (Z.shiftr (S + 96) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  unfold id in PVM.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegs mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia); change (Z.to_nat (5968 / 8)) with 746%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; dlia_l)
  end.
  recarry SB2 5684 MU WM. st_join SB2 SB3 SB23. st_join SB1 SB23 SB.   (* the state whole again *)
  try unfold A_DI_RA_W in K. try unfold A_DI_RA_P in K. try unfold DI_SIZE in K. try unfold adiA_frame in K. try unfold adi_strm in K. try unfold adi_s1 in K. try unfold adi_s2 in K. try unfold adi_x in K. try unfold shadow_of in K. try unfold SHB in K. let E := fresh "E" in pose proof ESVP as E; unfold id in E; try rewrite <- E in K; clear E. let E := fresh "E" in pose proof ESVS as E; unfold id in E; try rewrite <- E in K; clear E.   (* K as before *)
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1 | exact SB
            | exact SZS1].
Qed.

Lemma adiA_p_ok : adiA_p.
Proof.
  unfold adiA_p.
  intros RNG F fc sp lo pv S Q m zah zfh opq wr w9 ml strat lv W P body j8
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y21 y22 y25 y28 y29 y30 y31
    GEO FP SGEO SFP ST MI RT FR ZS SZP SB SZS ZA ZA2 ZO W9R MLR PR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SGEO as (S0 & S8 & SM & SA & PS & SI).
  destruct SFP as (RS & RSS).
  unfold_noK A_DI_RA_P K. unfold_noK A_DI_RA_H K. unfold_noK DI_SIZE K. unfold_noK adiA_frame K. unfold_noK adi_strm K. unfold_noK adi_s2 K. unfold_noK adi_s3 K. unfold_noK adi_x K.   (* K stays folded (speed) *)
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  st_split SB 28%nat SB1 SBr. st_split SBr 2%nat SB2 SB3. rebase SB2 (S + 204). rebase SB3 (S + 5888). shrink_parts SB2 SB3. hide SB2.   (* speed, see st_split *)
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, FR |- *. unfold SHB in SZP, SZS, RPVS, RSS, FR |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 80) 10. sh_atx ESVP SVP pv (pv + 48) 6.
  sh_atx ESVS SVS S (S + 132) 16.
  pose proof (munch_refl [(sp - 176, sp); (S + 112, S + 120)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  hide PVM. hide PVA.   (* speed (    ): the state store needs only SA / PS / SM *)
  (* add s6,s2,112 ; srl a1,s6,3 ; add a2,a1,s10 ; lbu shadow(S + 112) ; bnez ; sd a0 -> prev *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 112) 14. sh_rd SZS 14. zstep. zstep. if_false. zstep.
  (* lbu a0,0(s3) ; bnez ; lbu a0,0(s8) ; bnez ; sd a2,8(sp) ; lb a1,0(s7) = shadow(S + 132) ; ld a3 = zalloc ;
     ld a0 = opaque ; bnez a1 ; lw a1,132(s2) = hash_size ; li a2,2 ; jalr a3 *)
  sh_rd SZP 8. zstep. zstep. if_false. sh_rd SZP 10. zstep. zstep. if_false. unfold id in PVA. zstep.
  sh_rd SZS 16. zstep. sx0. zstep. zstep. zstep. if_false.
  zstep. rewrite (sx32_small (Z.shiftl 1 (ml + 7))) by (apply shl1_range; lia). zstep. zstep.
  rewrite ret_pc_even by lia.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 48) 6.
  sh_back ESVS SVS S (S + 132) 16.
  replace (SVS + 14) with (Z.shiftr (S + 112) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  unfold id in PVM.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegs mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia); change (Z.to_nat (5968 / 8)) with 746%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; dlia_l)
  end.
  recarry SB2 5684 MU WM. st_join SB2 SB3 SB23. st_join SB1 SB23 SB.   (* the state whole again *)
  try unfold A_DI_RA_P in K. try unfold A_DI_RA_H in K. try unfold DI_SIZE in K. try unfold adiA_frame in K. try unfold adi_strm in K. try unfold adi_s2 in K. try unfold adi_s3 in K. try unfold adi_x in K. try unfold shadow_of in K. try unfold SHB in K. let E := fresh "E" in pose proof ESVP as E; unfold id in E; try rewrite <- E in K; clear E. let E := fresh "E" in pose proof ESVS as E; unfold id in E; try rewrite <- E in K; clear E.   (* K as before *)
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1 | exact SB
            | exact SZS1].
Qed.

End Walk.
