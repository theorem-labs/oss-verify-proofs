(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/A_di5F.v (template md5         ) against the laid both
   Both/DUA/Zd/A_diStmt (        , b5's form), on the both deflateInit2_ (both listing l.95704-     ). What the both
   code does differently: `ld a7,32(sp)` (S + 96) before pending_buf_size's shadow test; the shadows of S + 96 / S + 112
   read back from slots 24 / 0, prev through s6 and the shadow of S + 120 through s8; and, after the four NULL tests,
   the check that pending_buf + lit_bufsize does not wrap (`not a2,a1 ; bltu a2,a5`), which closes on the statement's
   premise on B. No head is re-stated; the lemmas keep the template's names; the step comments are the both code's. *)
(*              (ASan deflate): the walk of DUA/Zd/A_diStmt's deflateInit2_ piece adiA_ok (pending_buf stored, all
   four buffers present: the last fields, the epilogue and the tail jump to deflateReset). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dikitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.   (* speed (         ): rw_cells_app, the state's split / join *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_new E X B k := match goal with |- context [Z.shiftr ?a 3 + 2147450880] => sh_atx E X B a k end.
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
(* speed (    ;          , the devices of the placed ASan r2                                  , word for word at the AU
   names): a store's mem_after_store runs `cbn [cells_size csize Nat.add]` over the whole cell list of the fact it
   writes; the state's sizes are unary nat literals summing to 5968 (this text's port: 7 sentences of 13-15 s, 110 s).
   The walk keeps the state in three parts: S .. S + 204, the two blobs S + 204 .. S + 5888 that no step touches,
   S + 5888 .. S + 5968. The two lists are built by eval cbv, H moved to (c1 ++ c2) by change: the kernel checks that
   cast by computing app. *)
Local Ltac st_split H k H1 H2 :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?cs =>
    let c1 := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let c2 := eval cbv beta iota delta [skipn] in (skipn k cs) in
    change (rw_cells sg mm A (c1 ++ c2)) in H;
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app sg mm A c1 c2)) in H;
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
    pose proof (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app sg mm A c1 c2) (conj H1 H2))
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

(** lit_bufsize read back by `lwu`, and pending_buf_size = lit_bufsize << 2 (U's ZdInitRawU forms) *)
Lemma zx32_lbs : forall ml, 1 <= ml <= 9 -> zx32 (Z_to_bv 64 (1 ≪ (ml + 6))) = Z_to_bv 64 (Z.shiftl 1 (ml + 6)).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

(** the walker's forms of pending_buf_size (lit << 2) and sym_end (lit * 3 - 3) *)
Lemma pbs_val : forall ml, 1 <= ml <= 9 -> (1 ≪ (ml + 6) mod 18446744073709551616) ≪ 2 = Z.shiftl 1 (ml + 6) * 4.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma symend_val' : forall ml, 1 <= ml <= 9 ->
  (1 ≪ (ml + 6) mod 18446744073709551616) ≪ 1 + 1 ≪ (ml + 6) + -3 = (Z.shiftl 1 (ml + 6) - 1) * 3.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma adiA_ok_ok : adiA_ok.
Proof.
  unfold adiA_ok.
  intros RNG F fc sp lo pv S Q m zah zfh opq wr w9 ml strat lv W P H B body
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y27 y28 y29 y30 y31
    GEO FP SGEO SFP ST MI RT FR ZS SZP SB SZS MLR WR PR HR BR BLR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct SGEO as (S0 & S8 & SM & SA & PS & SI).
  destruct SFP as (RS & RSS).
  (* both: the bounds the inserted wrap check of pending_buf + lit_bufsize closes on *)
  pose proof (lbs_range ml MLR) as LBR.
  (* speed (as the ASan twin): K stays folded; every store's `rewrite .. in *` would walk its unfolded state *)
  unfold A_DI_RA_B, A_DR, DI_SIZE, adiA_bframe, adiA_frame, adi_strm, adi_s4, adi_ok, adi_x in SM, SA, PS, RS, FR, ZS, SB, SZS, BLR |- *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  (* the state in three parts (speed, see st_split) *)
  st_split SB 28%nat SB1 SBr. st_split SBr 2%nat SB2 SB3. rebase SB2 (S + 204). rebase SB3 (S + 5888).
  hide SB2. hide ZS.   (* no step reads or writes them: carried once at the end (recarry) *)
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS, FR |- *. unfold SHB in SZS, RSS, FR |- *.
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVS SVS S (S + 120) 15. sh_atx ESVS SVS S (S + 5896) 737.
  replace (Z.shiftr (S + 112) 3 + 2147450880) with (SVS + 14) in FR
    by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  replace (Z.shiftr (S + 96) 3 + 2147450880) with (SVS + 12) in FR
    by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  pose proof (munch_refl [(S + 16, S + 32); (S + 72, S + 73); (S + 196, S + 204); (S + 5888, S + 5896); (S + 5904, S + 5908)] m)
    as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* + 0x484: add a2,s2,16 ; srl ; add ; lbu shadow(S + 16) ; bnez ; mv a1,a0 ; sd a0 -> pending_buf *)
  zstep. zstep. zstep. sh_new ESVS SVS S 2. sh_rd SZS 2. zstep. zstep. if_false. zstep. zstep.
  (* lb a2,0(s3) = shadow(S + 5896) ; ld a0 = strm ; ld a3 = strategy ; ld a4 = level ; bnez a2 *)
  sh_rd SZS 737. zstep. sx0. zstep. zstep. zstep. zstep. if_false.
  (* add a2,s2,24 ; srl ; add ; lbu shadow(S + 24) ; ld a7,32(sp) = S + 96 ; bnez ; lwu a5 = lit_bufsize ;
     sll a6,a5,2 ; sd a6 -> pending_buf_size *)
  zstep. zstep. zstep. sh_new ESVS SVS S 3. sh_rd SZS 3. zstep. zstep. zstep. if_false.
  zstep. rewrite (zx32_lbs _ MLR). zstep. zstep.
  (* ld a2,24(sp) ; lbu shadow(S + 96) ; bnez ; ld a2,0(a7) = window ; beqz *)
  zstep. sh_rd SZS 12. zstep. zstep. if_false. zstep. zstep. brF_f K0. clear K0.
  (* ld a2,0(sp) ; lbu shadow(S + 112) ; bnez ; ld a2,0(s6) = prev ; beqz *)
  zstep. sh_rd SZS 14. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* lbu a2,0(s8) = shadow(S + 120) ; bnez ; ld a2,56(sp) ; ld a2 = head ; beqz ; beqz a1 (pending_buf) *)
  sh_rd SZS 15. zstep. zstep. if_false. zstep. zstep. zstep. brF_f K2. clear K2. zstep. brF_f K3. clear K3.
  (* both: not a2,a1 ; bltu a2,a5 (pending_buf + lit_bufsize does not wrap) *)
  zstep. rewrite (zb_lxor_ones B) by lia. zstep. brF_f KW. clear KW.
  (* srl a2,s7,3 ; add ; lbu shadow(S + 5888) ; bnez ; add a1,a1,a5 ; sd a1 -> sym_buf *)
  zstep. zstep. sh_new ESVS SVS S 736. sh_rd SZS 736. zstep. zstep. if_false. zstep. zstep.
  (* add s7,s7,16 ; srl ; add ; lb shadow(S + 5904) ; bnez ; sll a1,a5,1 ; add a5,a1,a5 ; add a1,s2,196 ; add a5,-3 ;
     sw a5 -> sym_end *)
  zstep. zstep. zstep. sh_new ESVS SVS S 738. sh_rd SZS 738. zstep. sx0. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  (* srl ; add ; lb shadow(S + 196) ; bnez ; sw a4 -> level *)
  zstep. zstep. sh_new ESVS SVS S 24. sh_rd SZS 24. zstep. sx0. zstep. if_false. zstep.
  (* add a1,s2,200 ; srl ; add ; lb shadow(S + 200) ; bnez ; sw a3 -> strategy *)
  zstep. zstep. zstep. sh_new ESVS SVS S 25. sh_rd SZS 25. zstep. sx0. zstep. if_false. zstep.
  (* add a1,s2,72 ; srl ; add ; lb shadow(S + 72) ; bnez ; li a2,8 ; sb a2 -> method *)
  zstep. zstep. zstep. sh_new ESVS SVS S 9. sh_rd SZS 9. zstep. sx0. zstep. if_false. zstep. zstep.
  (* the 13 restores ; add sp,176 ; j deflateReset *)
  do 14 zstep. release_frame FR ST sp. zstep.
  replace (sp - 176 + 176) with sp by lia.
  recarry SB2 5684 MU WM. recarry ZS 40 MU WM.
  st_join SB2 SB3 SB23. st_join SB1 SB23 SB.   (* the state whole again *)
  (* both: here SB holds pending_buf_size and sym_end WITHOUT the `mod 2^64` that the template's pbs_val /
     symend_val' read (a       of SB, build zd48); the mod-free forms are rewritten instead *)
  first [ rewrite (pbs_val _ MLR) in SB
        | rewrite (Z.shiftl_mul_pow2 (Z.shiftl 1 (ml + 6)) 2) in SB by lia; change (2 ^ 2) with 4 in SB ].
  first [ rewrite (symend_val' _ MLR) in SB | rewrite (symend_val (Z.shiftl 1 (ml + 6))) in SB ].
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (eapply shz0_transport; [exact SZP | exact MU |];
          unfold shadow_of, SHB; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
          change (Z.of_nat (Z.to_nat (112 / 8))) with 14; cbn [disjoint_from];
          assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
            by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
          clear - SPB SM; repeat split; try exact I; lia);
    assert (SZS1 : shz0 psegs mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : rt_cellsA mm)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact ZS | exact SZP1 | exact SB | exact SZS1].
Qed.

End Walk.
