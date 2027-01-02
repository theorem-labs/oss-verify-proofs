(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/AsanW/F_fwritex_snA.v (replay-free) to D17b/DUA/Tr2/AsanW/F_fwritex_snA.v = relabel_a1 + repath_a1 (0 symbol +
   offset relabels); declines_a1 finds no decimal image literal left. Speed (    ): one `replace .. by lia` over
   Z.to_nat (n0 - (k + K')) runs its lia over Hk and HK' only (2.27 s user over the whole context). *)
(* reloc14 c0609d846f5b6073614764e0adcffa75 *)
(* mmap-port ((d), printf on ASan): DU/Pf/F_fwritex_sn.sn_out on the s16 ASan image in the footprint form: musl's
   __fwritex ([a1115]) on vsnprintf's FILE meets AsanW/F_printf_iface3.out_stmt3 for the memory sink
   AsanW/F_snfileA.SINK_sn. A chunk that fits the lent buffer is copied there (AsanW/F_fwritex_sn_gen.fwx_fit_plain_sn);
   otherwise __fwritex tail-calls sn_write (fwx_nofit_sn, then AsanW/F_sn_writeA.sn_write_specA), which flushes the
   buffered bytes and the chunk into the destination. The memcpy interceptor's premises come from out_stmt3's clean
   regions (the chunk's, the buffer span's, the destination's) and the sink's placement facts. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit Stdio_kit2 Stdio_kitI F_syscalls StdioFiles MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg F_snfileA F_fwritex_sn_gen F_sn_writeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Definition hideO (P : Prop) := P.
Ltac hideH H := lazymatch type of H with ?T => change T with (hideO T) in H end.

Section CANSEC1. Context {rc : runConstT}.

Lemma zb_firstnA : forall n l, zb (firstn n l) = firstn n (zb l).
Proof. intros. unfold zb. rewrite firstn_map. reflexivity. Qed.

Lemma rw_cells_CB0A : forall m B, 0 <= B -> B <= 2^64 -> rw_cells asegs m B [CB 0 []].
Proof.
  intros m B H0 H1. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes app]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

(** firstn over the flushed ++ (buffered ++ chunk) split, when the first part is whole or nothing follows *)
Lemma firstn_app_wholeA : forall (k K : nat) (fl rest : list byte),
  (k = length fl \/ (K = 0 /\ k <= length fl))%nat ->
  firstn (k + K) (fl ++ rest) = firstn k fl ++ firstn K rest.
Proof.
  intros k K fl rest [-> | [-> Hk]].
  - rewrite firstn_app. rewrite (firstn_all2 (n:=(length fl + K)%nat)) by lia. rewrite (firstn_all2 (n:=length fl)) by lia.
    replace (length fl + K - length fl)%nat with K by lia. reflexivity.
  - rewrite Nat.add_0_r, firstn_app. replace (k - length fl)%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

Ltac trc H MU WM := eapply rw_cells_transport; [exact H | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add snfile_cells]; lia].

Section SnOutA.
  Variables (Fp D n0 : Z) (vfrest : list cell) (modew : word).

  Theorem sn_outA : forall RB RDst : region,
    out_stmt3 Fp (SN_B Fp) SN_BS D (SN_DS n0) RB RDst (SINK_sn Fp D n0 vfrest modew) (TOPOK_sn Fp) OUT_sn.
  Proof.
    intros RB RDst.
    unfold out_stmt3, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF, TOPOK_sn, VF_FRAME, IVF_FRAME. intros until canary.
    intros HS BY RNGb LB Ha1 Ha2 ST LO GLO SPHI TQ SSP MI DF DB DD D1 D2 D3 D4 KH ENV RS INS RBc INB RDc IND
      RSTK RIMG RSRC RFP RBF RDD RRS RRB RRD S47.
    (* the caller sits below vfprintf's frame: the FILE and the buffer span are above sp (DF DB), and the span covers
       the FILE (D2 from D3); the remaining disjunctions are hidden from lia until used *)
    clear DF DB D2 GLO.
    destruct rs as [SLOs SHIs RLOs RHIs]. destruct RB as [SLOb SHIb RLOb RHIb]. destruct RDst as [SLOd SHId RLOd RHId].
    pose proof (rclean_shclean _ _ RS) as SHS. pose proof (rclean_lt _ _ RS) as LTS.
    pose proof (rclean_shclean _ _ RBc) as SHB. pose proof (rclean_lt _ _ RBc) as LTB.
    pose proof (rclean_shclean _ _ RDc) as SHD. pose proof (rclean_lt _ _ RDc) as LTD.
    pose proof (shclean_app_blk _ _ _ _ _ SHD) as ABD.
    clear RS RBc RDc.
    unfold inreg, rrng in *. cbn [r_lo r_hi r_rlo r_rhi] in *.
    assert (DAPP : D + (n0 + 1) <= KLOW \/ KHIGH <= D) by (clear - ABD IND; unfold app_blk in ABD; lia).
    clear ABD.
    unfold KHIGH in KH.
    hideH D1. hideH D3. hideH D4. hideH DD. hideH DAPP.
    destruct HS as (flushed & buffered & junkB & junkD & Eo & RNGo & LBuf & FC & BUF & CKD & VF & VFL & Hn0 & HD & HDhi & HFp & HFhi & SEP).
    hideH SEP.
    cbv zeta in CKD. destruct CKD as [CKC DST].
    unfold SNB, SNCK, SNB_OFF, VFREST, OUT_DEPTH, GLOBALS_TOP in *.
    remember (Z.min (zlength flushed) n0) as k eqn:Ek.
    assert (Hk : 0 <= k <= n0 /\ k <= zlength flushed) by (unfold zlength in *; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
    pose proof (rw_cells_bound _ _ _ _ DST) as BDb. cbn [cells_size csize Nat.add] in BDb.
    pose proof (rw_cells_bound _ _ _ _ BUF) as BBb. cbn [cells_size csize Nat.add] in BBb.
    pose proof (bytes_at_bound _ _ _ _ BY) as SB. rewrite zb_length in SB.
    pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rsp.
    unfold zlength in *.
    remember (bv_unsigned a0) as Sa eqn:ES. remember (Z.of_nat (length bs)) as l eqn:El. remember (Z.of_nat (length buffered)) as p eqn:Ep.
    assert (Ea0 : a0 = Z_to_bv 64 Sa) by (rewrite ES, Z_to_bv_bv_unsigned; reflexivity).
    (* the abstract step: OUT_sn appends *)
    unfold OUT_sn. apply implAM_upd. cbv beta.
    destruct (Z.le_gt_cases l (80 - p)) as [FIT | NOFIT].
    - (* the chunk fits the lent buffer: memcpy, wpos += l *)
      apply (proj1 (rw_cells_app asegs _ _ [_] _)) in BUF. destruct BUF as [BUF1 BUF2]. cbn [cells_size csize Nat.add] in BUF2. rewrite Nat.add_0_r in BUF2.
      assert (BUF2x : rw_cells asegs m (Fp - 400 + p) [CB (80 - length buffered)%nat junkB]).
      { match type of BUF2 with rw_cells _ _ ?a _ => replace (Fp - 400 + p)%Z with a by (rewrite ?zb_length; lia) end. exact BUF2. }
      clear BUF2.
      eapply evtF_mono.
      { eapply (fwx_fit_plain_sn RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                 Fp (Z_to_bv 64 0) (Fp - 400 + 80) (Fp - 400 + p) (Fp - 400) (Fp - 400) 80 modew (Fp + 232)
                 (80 - length buffered)%nat junkB (zb bs) Sa l lo SLOs SHIs RLOs RHIs SLOb SHIb RLOb RHIb).
        all: first
          [ exact FC | exact BUF2x | exact BY | exact Ea0 | exact Ha1 | exact Ha2 | exact ST | exact MI | exact ENV
          | exact SHS | exact SHB | exact RSTK | exact RIMG | exact RFP | exact RSRC | exact RRS | exact RRB
          | (rewrite zb_length; symmetry; exact El)
          | (unfold KHIGH; lia)
          | (apply ashsafe_cons_high; [lia|]; apply ashsafe_cons_high; [lia|]; apply ashsafe_nil)
          | (apply appW_cons; [right; unfold KHIGH; lia|]; apply appW_cons; [right; unfold KHIGH; lia|]; apply appW_nil)
          | (eapply rng_sub; [exact RBF | lia | lia])
          | (unfold hideO in D1; exact D1)
          | (unfold hideO in D3; clear - D3 Ep; lia)
          | lia
          | match goal with |- ?g => idtac "FITGOAL:" g; fail 1 end ]. }
      cbv beta. intros ms' P. unfold fwx_ret_post_sn in P. unfold out_post3, SR3.
      destruct P as (y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & m' & -> & MU & WM & MI' & ST' & FC' & BUF2' & SRC').
      exists y0, y1, y2, (Z_to_bv 64 l), b1, b2, b3, b4, b5, b6, b7, y3, y4, y5, y6, m'.
      split. { reflexivity. }
      split. { eapply munch_weaken; [|exact MU]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia. }
      split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
      split.
      { (* the sink with buffered ++ bs *)
        unfold SINK_sn. exists flushed, (buffered ++ bs), (skipn (length bs) junkB), junkD.
        unfold SNB, SNCK, SNB_OFF, VFREST, GLOBALS_TOP.
        split; [rewrite Eo, app_assoc; reflexivity|].
        split; [apply Forall_app; split; [exact RNGo | exact RNGb]|].
        split; [unfold zlength; rewrite length_app; lia|].
        split. { unfold zlength. rewrite length_app. replace (Fp - 400 + Z.of_nat (length buffered + length bs))%Z with (Fp - 400 + p + l)%Z by lia. exact FC'. }
        split.
        { assert (B1 : rw_cells asegs m' (Fp - 400) [CB (length buffered) (zb buffered)]).
          { eapply rw_cells_transport; [exact BUF1 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; rewrite ?zb_length; lia]. }
          rewrite zb_length in BUF2'.
          lazymatch goal with |- rw_cells _ _ _ (?c1 :: ?rest) => change (c1 :: rest) with ([] ++ [c1] ++ rest) end.
          replace (CB (length (buffered ++ bs)) (zb (buffered ++ bs)))
            with (CB (cells_size [CB (length buffered) (zb buffered); CB (length bs) (zb bs)]) (cells_bytes [CB (length buffered) (zb buffered); CB (length bs) (zb bs)]))
            by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r, length_app, zb_app; reflexivity).
          apply rw_cells_merge. cbn [app].
          apply (proj2 (rw_cells_app asegs _ _ [_] _)). split; [exact B1|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r.
          replace (length (buffered ++ bs)) with (length buffered + length bs)%nat by (rewrite length_app; reflexivity).
          replace (80 - (length buffered + length bs))%nat with (80 - length buffered - length (zb bs))%nat by (rewrite zb_length; lia).
          rewrite !zb_length. replace (Fp - 400 + Z.of_nat (length buffered))%Z with (Fp - 400 + p)%Z by lia. exact BUF2'. }
        split.
        { cbv zeta. unfold zlength. rewrite <- Ek. split.
          - trc CKC MU WM.
          - eapply rw_cells_transport; [exact DST | exact MU | exact WM |].
            unfold hideO in DD, SEP. cbn [disjoint_from cells_size csize Nat.add]. lia. }
        split. { trc VF MU WM. }
        unfold hideO in SEP. repeat (split; [first [exact VFL | lia]|]). lia. }
      split.
      { destruct SSP as [S1 S2]. unfold ssp_cells, got_ssp, ssp_guard in *. split.
        - trc S1 MU WM.
        - trc S2 MU WM. }
      exact SRC'.
    - (* no room: tail call sn_write, which flushes the buffered bytes and the chunk into the destination *)
      (* the destination: keep the k flushed bytes, hand [NUL slot ++ junk] to sn_write as one chunk *)
      apply (proj1 (rw_cells_app asegs _ _ [_] _)) in DST. destruct DST as [DSTk DREST]. cbn [cells_size csize Nat.add] in DREST. rewrite Nat.add_0_r in DREST.
      rewrite Z2Nat.id in DREST by lia.
      assert (DREST1 : rw_cells asegs m (D + k) [CB (Datatypes.S (Z.to_nat (n0 - k))) (Z_to_bv 8 0 :: junkD)]).
      { change [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD] with ([] ++ [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD] ++ []) in DREST.
        apply rw_cells_merge in DREST. cbn [cells_size cells_bytes csize cbytes app] in DREST. rewrite Nat.add_0_r, app_nil_r in DREST.
        replace (1 + Z.to_nat (n0 - k))%nat with (Datatypes.S (Z.to_nat (n0 - k))) in DREST by lia. exact DREST. }
      clear DREST.
      (* the buffered bytes as a byte string *)
      pose proof BUF as BUF0. apply (proj1 (rw_cells_app asegs _ _ [_] _)) in BUF0. destruct BUF0 as [BUF1 _].
      pose proof (rw_cells_bytes_at' _ _ _ _ BUF1) as PEND. cbn [cells_bytes cbytes app] in PEND. rewrite app_nil_r in PEND.
      (* 1. __fwritex up to the tail call *)
      eapply evtF_cut.
      { eapply (fwx_nofit_sn RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                 Fp (Z_to_bv 64 0) (Fp - 400 + 80) (Fp - 400 + p) (Fp - 400) (Fp - 400) 80 modew (Fp + 232) Sa l lo).
        all: first [ exact FC | exact Ea0 | exact Ha1 | exact Ha2 | exact ST | exact MI | exact RSTK | exact RFP | lia
                   | match goal with |- ?g => idtac "NOFITGOAL:" g; fail 1 end ]. }
      intros ms1 P1. unfold fwx_nofit_post_sn in P1.
      destruct P1 as (u0 & u2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1).
      (* the facts at m1: __fwritex changed only its stack *)
      assert (BY1 : bytes_at asegs m1 Sa (zb bs)).
      { eapply bytes_at_transport; [exact BY | exact MU1 | cbn [disjoint_from]; rewrite zb_length; unfold hideO in D1; lia]. }
      assert (PEND1 : bytes_at asegs m1 (Fp - 400) (zb buffered)).
      { eapply bytes_at_transport; [exact PEND | exact MU1 | cbn [disjoint_from]; rewrite zb_length; lia]. }
      assert (FC1 : rw_cells asegs m1 Fp (snfile_cells (Z_to_bv 64 0) (Fp - 400 + 80) (Fp - 400 + p) (Fp - 400) (Fp - 400) 80 modew (Fp + 232))) by trc FC MU1 WM1.
      assert (BUFm1 : rw_cells asegs m1 (Fp - 400) [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]) by trc BUF MU1 WM1.
      assert (CKC1 : rw_cells asegs m1 (Fp + 232) [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]) by trc CKC MU1 WM1.
      assert (VF1 : rw_cells asegs m1 (Fp - 320) vfrest) by trc VF MU1 WM1.
      assert (DSTk1 : rw_cells asegs m1 D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed))]).
      { eapply rw_cells_transport; [exact DSTk | exact MU1 | exact WM1 |]. unfold hideO in DD. cbn [disjoint_from cells_size csize Nat.add]. lia. }
      assert (DR1 : rw_cells asegs m1 (D + k) [CB (Datatypes.S (Z.to_nat (n0 - k))) (Z_to_bv 8 0 :: junkD)]).
      { eapply rw_cells_transport; [exact DREST1 | exact MU1 | exact WM1 |]. unfold hideO in DD. cbn [disjoint_from cells_size csize Nat.add]. lia. }
      (* the interceptor's facts at m1 *)
      assert (APW1 : appW [(lo, bv_unsigned sp)]) by (apply appW_cons; [right; unfold KHIGH; lia | apply appW_nil]).
      assert (SAF1 : ashsafe [(lo, bv_unsigned sp)]) by (apply ashsafe_cons_high; [lia | apply ashsafe_nil]).
      pose proof (ashenv_transport _ _ _ ENV MU1 WM1 SAF1) as ENV1.
      pose proof (shclean_transport_app _ _ _ _ _ _ _ SHS MU1 WM1 APW1 LTS) as SHS1.
      pose proof (shclean_transport_app _ _ _ _ _ _ _ SHB MU1 WM1 APW1 LTB) as SHB1.
      pose proof (shclean_transport_app _ _ _ _ _ _ _ SHD MU1 WM1 APW1 LTD) as SHD1.
      rewrite Ep in FC1.
      (* 2. sn_write *)
      eapply evtF_mono.
      { eapply (sn_write_specA RNG ra sp gp tp u0 (Z_to_bv 64 SN_WRITE) u2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 Sa) (Z_to_bv 64 l) c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m1
                 Fp (D + k) (n0 - k) (Fp - 400) Sa l (Z_to_bv 64 0) modew (Fp - 400 + 80) 80 (zb buffered) (zb bs) (Z_to_bv 8 0 :: junkD) (Datatypes.S (Z.to_nat (n0 - k))) lo
                 SLOb SHIb RLOb RHIb SLOs SHIs RLOs RHIs SLOd SHId RLOd RHId).
        all: unfold SNB_OFF, zlength; rewrite ?zb_length.
        all: first
          [ reflexivity | exact FC1 | exact CKC1 | exact DR1 | exact PEND1 | exact ST1 | exact MI1 | exact ENV1
          | exact SHB1 | exact SHD1 | exact RSTK | exact RIMG | exact RSRC | exact RRB | exact RRS | exact RRD
          | (right; exact BY1)
          | (right; exact RSRC)
          | (symmetry; exact El)
          | (unfold KHIGH; lia)
          | (unfold snwW; repeat (apply ashsafe_cons_high; [lia|]); apply ashsafe_nil)
          | (unfold snwW; apply appW_cons; [right; unfold KHIGH; lia|]; apply appW_cons; [right; unfold KHIGH; lia|];
             apply appW_cons; [unfold hideO in DAPP; cbn [fst snd]; unfold KHIGH, KLOW in *; lia|];
             apply appW_cons; [right; unfold KHIGH; lia|]; apply appW_cons; [right; unfold KHIGH; lia|]; apply appW_nil)
          | (unfold snw_src; right; split; [exact SHS1|]; lia)
          | (eapply rng_sub; [exact RBF | lia | lia])
          | (eapply rng_sub; [exact RDD | lia | lia])
          | (unfold hideO in SEP; clear - SEP Hk; lia)
          | (unfold hideO in DD; clear - DD Hk; lia)
          | (right; unfold hideO in D1, D3, D4; split; [exact D1|]; split; [clear - D3; lia | clear - D4 Hk; lia])
          | lia
          | match goal with |- ?g => idtac "SNWGOAL:" g; fail 1 end ]. }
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
      split. { reflexivity. }
      split. { unfold snwW in MU2. eapply munch_trans; [eapply munch_weaken; [|exact MU1] | eapply munch_weaken; [|exact MU2]];
               unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia. }
      split; [eapply wmono_trans; [exact WM1 | exact WM2]|]. split; [exact MI2|]. split; [exact ST2|].
      unfold snwW in MU2.
      split.
      { (* the sink: everything flushed, nothing buffered *)
        unfold SINK_sn. exists (flushed ++ (buffered ++ bs)), (@nil Z), (zb buffered ++ junkB), (skipn (Z.to_nat K') junkD).
        unfold SNB, SNCK, SNB_OFF, VFREST, GLOBALS_TOP. unfold zlength.
        split; [rewrite Eo, app_nil_r, app_assoc; reflexivity|].
        split; [apply Forall_app; split; [exact RNGo | exact RNGb]|].
        split; [cbn; lia|].
        split. { cbn [length]. replace (Fp - 400 + Z.of_nat 0)%Z with (Fp - 400)%Z by lia. exact FC2. }
        split.
        { change (zb (@nil Z)) with (@nil byte). cbn [length Nat.sub].
          assert (BUF' : rw_cells asegs m2 (Fp - 400) [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]).
          { eapply rw_cells_transport; [exact BUFm1 | exact MU2 | exact WM2 |]. unfold hideO in SEP. cbn [disjoint_from cells_size csize Nat.add]. lia. }
          change [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB] with ([] ++ [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB] ++ []) in BUF'.
          apply rw_cells_merge in BUF'. cbn [cells_size cells_bytes csize cbytes app] in BUF'. rewrite Nat.add_0_r, app_nil_r in BUF'.
          replace (length buffered + (80 - length buffered))%nat with 80%nat in BUF' by lia.
          apply (proj2 (rw_cells_app asegs _ _ [_] _)). split; [apply rw_cells_CB0A; lia|]. cbn [cells_size csize Nat.add]. rewrite Z.add_0_r. exact BUF'. }
        split.
        { cbv zeta. rewrite !length_app. rewrite !Nat2Z.inj_add. rewrite <- El, <- Ep.
          rewrite Ek'. split.
          - replace (D + (k + K'))%Z with (D + k + K')%Z by lia. replace (n0 - (k + K'))%Z with (n0 - k - K')%Z by lia. exact CK2.
          - (* the destination *)
            assert (DSTk' : rw_cells asegs m2 D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed))]).
            { eapply rw_cells_transport; [exact DSTk1 | exact MU2 | exact WM2 |]. unfold hideO in SEP, DD. cbn [disjoint_from cells_size csize Nat.add]. lia. }
            replace (Z.to_nat (k + K')) with (Z.to_nat k + Z.to_nat K')%nat by lia.
            rewrite zb_firstnA, zb_app, zb_app. rewrite (firstn_app_wholeA (Z.to_nat k) (Z.to_nat K') (zb flushed) (zb buffered ++ zb bs)) by (rewrite zb_length; lia).
            lazymatch goal with |- rw_cells _ _ D (?c1 :: ?rest) => change (c1 :: rest) with ([] ++ [c1] ++ rest) end.
            replace (CB (Z.to_nat k + Z.to_nat K') (firstn (Z.to_nat k) (zb flushed) ++ firstn (Z.to_nat K') (zb buffered ++ zb bs)))
              with (CB (cells_size [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered ++ zb bs))])
                       (cells_bytes [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered ++ zb bs))]))
              by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r; reflexivity).
            apply rw_cells_merge. cbn [app].
            apply (proj2 (rw_cells_app asegs _ _ [_] _)). split; [rewrite <- zb_firstnA; exact DSTk'|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia.
            replace (Z.to_nat (n0 - (k + K'))) with (Datatypes.S (Z.to_nat (n0 - k)) - Datatypes.S (Z.to_nat K'))%nat by (clear - Hk HK'; lia).
            replace (skipn (Z.to_nat K') junkD) with (skipn (Datatypes.S (Z.to_nat K')) (Z_to_bv 8 0 :: junkD)) by reflexivity.
            exact DST2. }
        split. { eapply rw_cells_transport; [exact VF1 | exact MU2 | exact WM2 |]. unfold hideO in SEP. cbn [disjoint_from]. lia. }
        unfold hideO in SEP. repeat (split; [first [exact VFL | lia]|]). lia. }
      split.
      { destruct SSP as [S1 S2]. unfold ssp_cells, got_ssp, ssp_guard in *.
        assert (MU12 : munch [(lo, bv_unsigned sp); (Fp + 232, Fp + 248); (D + k, D + k + (n0 - k) + 1); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m m2).
        { eapply munch_trans; [eapply munch_weaken; [|exact MU1] | exact MU2]. unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia. }
        pose proof (wmono_trans _ _ _ _ WM1 WM2) as WM12. split.
        - trc S1 MU12 WM12.
        - trc S2 MU12 WM12. }
      destruct CH2 as [L0 | BY2]; [exfalso; lia|]. exact BY2.
  Qed.
End SnOutA.

End CANSEC1.
