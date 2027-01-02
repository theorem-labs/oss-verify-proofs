(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_syscalls F_memcpy StdioFiles Stdio_kit Stdio_kit2 F_fwritex_gen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_snfile F_sn_write F_fwritex_sn F_snfile2 F_sn_write2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Section SnOut2.
  Variables (Fp D n0 : Z) (vfrest : list cell) (modew : word) (jD0 : list byte).
  Let SINK := SINK_sn2 Fp D n0 vfrest modew jD0.

  Theorem sn2_out : out_stmt3 Fp (SN_B Fp) SN_BS D (SN_DS n0) SINK (TOPOK_sn Fp) OUT_sn.
  Proof.
    unfold out_stmt3, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF, TOPOK_sn, VF_FRAME. intros until canary.
    intros HS BY RNG LB Ha1 Ha2 ST LO GLO SPHI TQ SSP MI DF DB DD D1 D2 D3 D4 D5.
    

    clear DF DB D2. hideH D1. hideH D3. hideH D4.
    destruct HS as (flushed & buffered & junkB & Eo & RNGo & LBuf & FC & BUF & CKD & LJ & VF & VFL & Hn0 & HD & HDhi & HFp & HFhi & SEP).
    cbv zeta in CKD. destruct CKD as [CKC DST].
    unfold SNB, SNCK, SNB_OFF, OUT_DEPTH, GLOBALS_TOP in *.
    remember (Z.min (zlength flushed) n0) as k eqn:Ek.
    assert (Hk : 0 <= k <= n0 /\ k <= zlength flushed) by (unfold zlength in *; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
    remember (skipn (Datatypes.S (Z.to_nat k)) jD0) as junkD eqn:EjD.
    pose proof (rw_cells_bound _ _ _ _ DST) as BDb. cbn [cells_size csize Nat.add] in BDb.
    pose proof (rw_cells_bound _ _ _ _ BUF) as BBb. cbn [cells_size csize Nat.add] in BBb.
    pose proof (bytes_at_bound _ _ _ _ BY) as SB. rewrite zb_length in SB.
    pose proof (rw_CB_length _ _ _ _ (proj1 (proj1 (rw_cells_app psegsUS _ _ [_] _) BUF))) as LBF. rewrite zb_length in LBF.
    pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rsp.
    unfold zlength in *.
    remember (bv_unsigned a0) as S eqn:ES. remember (Z.of_nat (length bs)) as l eqn:El. remember (Z.of_nat (length buffered)) as p eqn:Ep.
    assert (Ea0 : a0 = Z_to_bv 64 S) by (rewrite ES, Z_to_bv_bv_unsigned; reflexivity).
    unfold OUT_sn. apply implM_upd.
    destruct (Z.le_gt_cases l (80 - p)) as [FIT | NOFIT].
    -  
      apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in BUF. destruct BUF as [BUF1 BUF2]. cbn [cells_size csize Nat.add] in BUF2. rewrite Nat.add_0_r in BUF2.
      assert (BUF2x : rw_cells psegsUS m (Fp - 352 + p) [CB (80 - length buffered)%nat junkB]).
      { match type of BUF2 with rw_cells _ _ ?a _ => replace (Fp - 352 + p)%Z with a by (rewrite ?zb_length; lia) end. exact BUF2. }
      clear BUF2.
      eapply evt_mono.
      { unfold hide in D1, D3.
        eapply (fwxsn_fit ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                 Fp (Z_to_bv 64 0) (Fp - 352 + 80) (Fp - 352 + p) (Fp - 352) (Fp - 352) 80 (Fp + 232) modew
                 (80 - length buffered)%nat junkB (zb bs) S l lo);
          rewrite ?zb_length; try eassumption; try lia.
        all: first [ exact BUF2x
                   | rewrite Ha1, El; reflexivity
                   | match goal with |- ?g => idtac "FITGOAL:" g end ]. }
      cbv beta. intros ms' P. unfold fwxsn_ret_post in P. unfold out_post3, SR3.
      destruct P as (y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & m' & -> & MU & WM & MI' & ST' & FC' & BUF2' & SRC').
      exists y0, y1, y2, (Z_to_bv 64 l), b1, b2, b3, b4, b5, b6, b7, y3, y4, y5, y6, m'.
      split. { rewrite El. reflexivity. }
      split. { eapply munch_weaken; [|exact MU]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia. }
      split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
      split.
      { exists flushed, (buffered ++ bs), (skipn (length bs) junkB). unfold SNB, SNCK, SNB_OFF.
        split; [rewrite Eo; first [rewrite app_assoc; reflexivity | rewrite <- app_assoc; reflexivity | reflexivity] |].
        split; [apply Forall_app; split; [first [exact RNGo | rewrite Eo; exact RNGo | rewrite <- Eo; exact RNGo] | exact RNG]|].
        split; [unfold zlength; rewrite length_app; lia|].
        split. { unfold zlength. rewrite length_app. eapply (fun HH => HH). replace (Fp - 352 + Z.of_nat (length buffered + length bs))%Z with (Fp - 352 + p + l)%Z by lia. exact FC'. }
        split.
        { assert (B1 : rw_cells psegsUS m' (Fp - 352) [CB (length buffered) (zb buffered)]).
          { eapply rw_cells_transport; [exact BUF1 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; rewrite ?zb_length; lia]. }
          rewrite zb_length in BUF2'.
          lazymatch goal with |- rw_cells _ _ _ (?c1 :: ?rest) => change (c1 :: rest) with ([] ++ [c1] ++ rest) end.
          replace (CB (length (buffered ++ bs)) (zb (buffered ++ bs)))
            with (CB (cells_size [CB (length buffered) (zb buffered); CB (length bs) (zb bs)]) (cells_bytes [CB (length buffered) (zb buffered); CB (length bs) (zb bs)]))
            by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r, length_app, zb_app; reflexivity).
          apply rw_cells_merge. cbn [app].
          apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact B1|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r.
          replace (length (buffered ++ bs)) with (length buffered + length bs)%nat by (rewrite length_app; reflexivity).
          replace (80 - (length buffered + length bs))%nat with (80 - length buffered - length (zb bs))%nat by (rewrite zb_length; lia).
          rewrite !zb_length. eapply (fun HH => HH). replace (Fp - 352 + Z.of_nat (length buffered))%Z with (Fp - 352 + p)%Z by lia. rewrite ?zb_length in BUF2'. exact BUF2'. }
        split.
        { cbv zeta. unfold zlength. rewrite <- Ek. split.
          - eapply rw_cells_transport; [exact CKC | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia].
          - rewrite <- EjD. eapply rw_cells_transport; [exact DST | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
        split; [exact LJ|].
        split. { eapply rw_cells_transport; [exact VF | exact MU | exact WM | cbn [disjoint_from]; lia]. }
        unfold GLOBALS_TOP, SNB_OFF in *. repeat (split; [first [exact VFL | lia]|]). first [exact SEP | lia]. }
      split.
      { destruct SSP as [S1 S2]. unfold ssp_cells, got_ssp, ssp_guard in *. split.
        - eapply rw_cells_transport; [exact S1 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia].
        - eapply rw_cells_transport; [exact S2 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
      first [exact SRC' | rewrite <- ES; exact SRC' | rewrite ES; exact SRC'].
    -  
      apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in DST. destruct DST as [DSTk DREST]. cbn [cells_size csize Nat.add] in DREST. rewrite Nat.add_0_r in DREST.
      rewrite Z2Nat.id in DREST by lia.
      pose proof (rw_CB_length _ _ _ _ (proj2 (proj1 (rw_cells_app psegsUS _ _ [_] _) DREST))) as LJD.
      assert (DREST1 : rw_cells psegsUS m (D + k) [CB (Datatypes.S (Z.to_nat (n0 - k))) (Z_to_bv 8 0 :: junkD)]).
      { change [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD] with ([] ++ [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD] ++ []) in DREST.
        apply rw_cells_merge in DREST. cbn [cells_size cells_bytes csize cbytes app] in DREST. rewrite Nat.add_0_r, app_nil_r in DREST.
        replace (1 + Z.to_nat (n0 - k))%nat with (Datatypes.S (Z.to_nat (n0 - k))) in DREST by lia. exact DREST. }
      clear DREST.
      pose proof BUF as BUF0. apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in BUF0. destruct BUF0 as [BUF1 _].
      pose proof (rw_cells_bytes_at' _ _ _ _ BUF1) as PEND. cbn [cells_bytes cbytes app] in PEND. rewrite app_nil_r in PEND.
      eapply evt_cut.
      { eapply (fwxsn_nofit ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                 Fp (Z_to_bv 64 0) (Fp - 352 + 80) (Fp - 352 + p) (Fp - 352) (Fp - 352) 80 (Fp + 232) modew S l lo);
          try eassumption; try lia.
        all: first [ rewrite Ha1, El; reflexivity
                   | match goal with |- ?g => idtac "NOFITGOAL:" g end ]. }
      cbv beta. intros ms1 P1. unfold fwxsn_nofit_post in P1.
      destruct P1 as (u0 & u2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1).
      assert (BY1 : bytes_at psegsUS m1 S (zb bs)).
      { unfold hide in D1. eapply bytes_at_transport; [exact BY | exact MU1 | cbn [disjoint_from]; rewrite zb_length; lia]. }
      clear BY.
      lazymatch type of MU1 with munch _ ?mm _ => transport_after_call psegsUS mm m1 MU1 WM1 end.
      replace (Fp - 352 + p)%Z with (Fp - 352 + Z.of_nat (length buffered))%Z in FC by lia.
      eapply evt_mono.
      { eapply (sn_write_spec2 ra sp gp tp u0 (Z_to_bv 64 SN_WRITE) u2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 l) c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m1
                 Fp (D + k) (n0 - k) (Fp - 352) S l (Z_to_bv 64 0) modew (Fp - 352 + 80) 80 (zb buffered) (zb bs) (Z_to_bv 8 0 :: junkD) (Datatypes.S (Z.to_nat (n0 - k))) lo);
          unfold SNB_OFF, GLOBALS_TOP, zlength; rewrite ?zb_length; try eassumption; try reflexivity; try lia.
        all: first [ right; exact BY1
                   | right; unfold hide in D1, D3, D4; split; [exact D1|]; split; [clear -D3; lia|clear -D4 Hk; lia]
                   | match goal with |- ?g => idtac "SNWGOAL:" g end ]. }
      cbv beta. intros ms2 P2. unfold sn_write_post in P2. cbv zeta in P2. unfold SNB_OFF in P2.
      destruct P2 as (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & CK2 & DST2 & PEND2 & CH2).
      unfold zlength in *. rewrite ?zb_length in CK2. rewrite ?zb_length in DST2.
      remember (Z.min (n0 - k) (Z.of_nat (length buffered) + l)) as K' eqn:EK'.
      assert (HK' : 0 <= K' <= n0 - k /\ K' <= p + l) by (destruct (Z.min_spec (n0 - k) (Z.of_nat (length buffered) + l)) as [[? E]|[? E]]; rewrite E in EK'; lia).
      assert (Ek' : Z.min (Z.of_nat (length flushed) + (p + l)) n0 = k + K').
      { destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek;
        destruct (Z.min_spec (n0 - k) (Z.of_nat (length buffered) + l)) as [[? E']|[? E']]; rewrite E' in EK';
        destruct (Z.min_spec (Z.of_nat (length flushed) + (p + l)) n0) as [[? E'']|[? E'']]; rewrite E''; lia. }
      unfold out_post3, SR3.
      exists v0, v1, v2, (Z_to_bv 64 l), e1, e2, e3, e4, e5, e6, e7, v3, v4, v5, v6, m2.
      split. { rewrite El. reflexivity. }
      split. { eapply munch_trans; [eapply munch_weaken; [|exact MU1] | eapply munch_weaken; [|exact MU2]]; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia. }
      split; [eapply wmono_trans; [exact WM1 | exact WM2]|]. split; [exact MI2|]. split; [exact ST2|].
      split.
      {  
        exists (flushed ++ (buffered ++ bs)), (@nil Z), (zb buffered ++ junkB). unfold SNB, SNCK, SNB_OFF. unfold zlength.
        split; [rewrite Eo, app_nil_r; first [rewrite app_assoc; reflexivity | rewrite <- app_assoc; reflexivity | reflexivity] |].
        split; [apply Forall_app; split; [first [exact RNGo | rewrite Eo; exact RNGo | rewrite <- Eo; exact RNGo] | exact RNG]|].
        split; [cbn; lia|].
        split. { cbn [length]. eapply (fun HH => HH). replace (Fp - 352 + Z.of_nat 0)%Z with (Fp - 352)%Z by lia. exact FC2. }
        split.
        { change (zb (@nil Z)) with (@nil byte). cbn [length Nat.sub].
          assert (BUF' : rw_cells psegsUS m2 (Fp - 352) [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]).
          { eapply rw_cells_transport; [ | exact MU2 | exact WM2 | cbn [disjoint_from cells_size csize Nat.add]; lia].
            match goal with H : rw_cells _ m1 (Fp - 352) [CB (length buffered) _; _] |- _ => exact H end. }
          change [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB] with ([] ++ [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB] ++ []) in BUF'.
          apply rw_cells_merge in BUF'. cbn [cells_size cells_bytes csize cbytes app] in BUF'. rewrite Nat.add_0_r, app_nil_r in BUF'.
          replace (length buffered + (80 - length buffered))%nat with 80%nat in BUF' by lia.
          apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [apply rw_cells_CB0; lia|]. cbn [cells_size csize Nat.add]. rewrite Z.add_0_r. exact BUF'. }
        split.
        { cbv zeta. rewrite !length_app. rewrite !Nat2Z.inj_add. rewrite <- El, <- Ep. replace (Z.of_nat (length flushed) + (p + l))%Z with (Z.of_nat (length flushed) + (p + l))%Z by lia.
          rewrite Ek'. split.
          - eapply (fun HH => HH). replace (D + (k + K'))%Z with (D + k + K')%Z by lia. replace (n0 - (k + K'))%Z with (n0 - k - K')%Z by lia. exact CK2.
          - assert (DSTk' : rw_cells psegsUS m2 D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed))]).
            { eapply rw_cells_transport; [ | exact MU2 | exact WM2 | cbn [disjoint_from cells_size csize Nat.add]; lia].
              match goal with H : rw_cells _ m1 D [CB (Z.to_nat k) _] |- _ => exact H end. }
            replace (Z.to_nat (k + K')) with (Z.to_nat k + Z.to_nat K')%nat by (clear - Hk HK'; lia).
            rewrite zb_firstn, zb_app, zb_app. rewrite (firstn_app_whole (Z.to_nat k) (Z.to_nat K') (zb flushed) (zb buffered ++ zb bs)) by (rewrite zb_length; lia).
            lazymatch goal with |- rw_cells _ _ D (?c1 :: ?rest) => change (c1 :: rest) with ([] ++ [c1] ++ rest) end.
            replace (CB (Z.to_nat k + Z.to_nat K') (firstn (Z.to_nat k) (zb flushed) ++ firstn (Z.to_nat K') (zb buffered ++ zb bs)))
              with (CB (cells_size [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered ++ zb bs))])
                       (cells_bytes [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered ++ zb bs))]))
              by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r; reflexivity).
            apply rw_cells_merge. cbn [app].
            apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [rewrite <- zb_firstn; exact DSTk'|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia.
            replace (Z.to_nat (n0 - (k + K'))) with (Datatypes.S (Z.to_nat (n0 - k)) - Datatypes.S (Z.to_nat K'))%nat by (clear - HK'; lia).
             
            replace (skipn (Datatypes.S (Z.to_nat k + Z.to_nat K')) jD0) with (skipn (Datatypes.S (Z.to_nat K')) (Z_to_bv 8 0 :: junkD)).
            + exact DST2.
            + rewrite EjD.
              change (skipn (Datatypes.S (Z.to_nat K')) (Z_to_bv 8 0 :: skipn (Datatypes.S (Z.to_nat k)) jD0))
                with (skipn (Z.to_nat K') (skipn (Datatypes.S (Z.to_nat k)) jD0)).
              rewrite skipn_skipn. f_equal. lia. }
        split; [exact LJ|].
        split. { eapply rw_cells_transport; [ | exact MU2 | exact WM2 | cbn [disjoint_from]; lia]. match goal with H : rw_cells _ m1 (Fp - 272) vfrest |- _ => exact H end. }
        unfold GLOBALS_TOP, SNB_OFF in *. repeat (split; [first [exact VFL | lia]|]). first [exact SEP | lia]. }
      split.
      { destruct SSP as [S1 S2]. unfold ssp_cells, got_ssp, ssp_guard in *.
        assert (MU12 : munch [(lo, bv_unsigned sp); (Fp + 232, Fp + 248); (D + k, D + k + (n0 - k) + 1); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m m2).
        { eapply munch_trans; [eapply munch_weaken; [|exact MU1] | exact MU2]. unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia. }
        pose proof (wmono_trans _ _ _ _ WM1 WM2) as WM12. split.
        - eapply rw_cells_transport; [exact S1 | exact MU12 | exact WM12 | cbn [disjoint_from cells_size csize Nat.add]; lia].
        - eapply rw_cells_transport; [exact S2 | exact MU12 | exact WM12 | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
      destruct CH2 as [L0 | BY2]; [exfalso; lia|]. first [exact BY2 | rewrite <- ES; exact BY2 | rewrite ES; exact BY2].
  Qed.
End SnOut2.
