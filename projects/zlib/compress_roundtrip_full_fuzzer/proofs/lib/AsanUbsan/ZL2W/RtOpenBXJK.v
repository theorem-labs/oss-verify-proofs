(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (       ,           ; RtM2FileBX stage 2):                   (       's             ) over                  , md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * ZL2W.RtOpenBXJK — the open callee's K spec at AX (mmap-port,           ;           FUZZJ (A2),        "census
    every open call"; g-residue's r-cf6 shapes, kspec6 RtM2FileDefsJKB 701197a6: the no-slash conjunct, errno by the
    instance (option (ii'), no nerr)).  NEW.
    [rta_open_AXJK]: RtM2FileDefsJKB.rta_open_specJK at the AX instance (e := RtMSpecA.reffA, env := envAX, frame :=
    frameAX, the link RtEnvBXLawsJK2.glk2), from unit-d's J impl [open_implJ]
    (ZL2W/DiagIoIfaceJB; OPNJ_RTBA in ZL2W/DrvJRtba at RTBA) by JM_bind, JM_reach and JM_ret over RtMSpec.s_open.
    - the descriptor's range 3..4096: unit-d's route (      ), as W5D/DrvMainA3 l.1541-1589: JM_reach adds the leaf,
      [msys_leafR] (DrvMainA3's msys_leaf at any state type) gives dec_open's answer, Lib/Decode.dec_plain_Some its
      bounds;
    - the path: the owned block (p, k) holds the name and its NUL (cstr), no NUL inside it (cstr's byte range), no '/'
      (the pre), and lies below lo (a live block);
    - the stack guard's cells: the GOT word from AF's af_got_lib, the guard's own word in any memory ([ssp_anyR]);
    - the post: musl's open writes at most the 128 bytes below sp and (on an error) the errno cell, so frame / keeps /
      env are read off the munch, as in ZL2W/RtCloseBXJK.
    Named hypotheses: [OPNJ], [AF], [K5] [KSH], RtEnvAXLawsJK2's [ART_flag_place] word for word, [ERRNS] (the
    instance's client statics miss the errno cell: (ii'), as RtCloseBXJK r1), [FSTK] (128 bytes), [COSTC]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2FileDefs
  AsanUbsan.ZL2W.RtM2FileDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2Defs
  AsanUbsan.ZL2W.RtM2FileDefsJKB AsanUbsan.ZL2W.GzCallJB AsanUbsan.ZL2W.RtEnvBXLawsJK2 AsanUbsan.ZL2W.RtW5AGlueBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DiagIoIfaceJB
  AsanUbsan.ZL2W.RtCloseBXJK.
(*          (B twin of           's JK2 RtOpenAXJK         ): the stream open at RT_O_FLAGS, node NOpen *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DiagIoIfaceJFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_iface AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_libiface
  AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.DrvErrnoA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.Fcsr0 ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Lib.ITreeLeaf.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** W5D/DrvMainA3's msys_leaf, at any state type: a leaf of [msys n dec] is a decoded answer, the state kept *)
Lemma msys_leafR : forall {St A : Type} (n : node) (dec : resp -> option A) (s : St) a s',
  ITreeLeaf.tleaf ((ubsan_halts.Spec.Monad.msys n dec) s) (Exc.Ok (a, s')) -> exists rsp, dec rsp = Some a /\ s' = s.
Proof.
  intros St A n dec s a s' H. unfold ubsan_halts.Spec.Monad.msys, enode in H. cbn in H. destruct H as [rsp H]. exists
    rsp.
  destruct (dec rsp); cbn in H; inversion H; subst; auto.
Qed.

(** eight bytes as a C8 cell (W5D/DrvErrnoA.cells_c4_of' at 8) *)
Lemma cells_c8_ofR : forall SEGS m a bs, length bs = 8%nat -> bytes_at SEGS m a bs -> exists v, cells_at SEGS m a [C8 v].
Proof.
  intros SEGS m a bs Hl Hb. exists (Z_to_bv 64 (bytes_le_to_Z bs)). split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le8, word_to_le_bytes.
  pose proof (bytes_le_to_Z_bound bs) as Bd. rewrite Hl in Bd. change (2 ^ (8 * Z.of_nat 8)) with 18446744073709551616 in Bd.
  pose proof (bytes_le_to_Z_nonneg bs) as Bn.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  rewrite <- Hl at 1. rewrite W5E.DrvErrnoA.Z_to_le_bytes_to_Z'. exact Hb.
Qed.

Lemma seg_rw_sspR : W5E.DrvErrnoA.seg_rw_ok psegs AsanUbsan.W5B.A.D_iface.SSP_GUARD 8 = true. Proof. vm_compute.
  reflexivity. Qed.

(** the stack guard's word, in any memory *)
Lemma ssp_anyR : forall m : mem, exists g, ro_cells psegs m AsanUbsan.W5B.A.D_iface.SSP_GUARD [C8 g].
Proof.
  intros m. destruct (W5E.DrvErrnoA.seg_rw_ok_sound _ _ _ seg_rw_sspR m) as [_ Se].
  destruct (W5E.DrvErrnoA.stk_bytes' psegs m AsanUbsan.W5B.A.D_iface.SSP_GUARD 8 Se) as (bs & Hl & Hb).
  destruct (cells_c8_ofR _ _ _ _ Hl Hb) as [g Hg]. exists g. exact Hg.
Qed.

Section OpenAXJK.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : AsanUbsan.W5B.A.RT_iface.rt_sig.
Local Notation rts := (AsanUbsan.W5B.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.
Variable fstk : rt_fcallee -> Z.
Variable cost_open : list (Core.ZL2.RtMSpec.gptr * Z) -> Core.ZL2.RtMSpec.gptr -> Z -> list Z -> Z.

(** unit-d's J impl of open (DrvJRtba.OPNJ_RTBA at RTBA) *)
Hypothesis OPNJ : @DiagIoIfaceJFB.open_implJF step nexit silent MR RT ubsan_halts.Spec.Prog.PState.
Hypothesis AF : AsanUbsan.W5B.A.RT_iface.art_facts RT.
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> AsanUbsan.W5B.A.RT_iface.rt_frames RT
    Σ' = AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ -> AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ' =
    AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> sha_consts m.
(** RtEnvAXLawsJK2's ART_flag_place, word for word at this instance *)
Hypothesis ART_flag_place : forall Σ m f, AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
(** the instance's client statics exclude libc's errno cell ((ii'), as RtCloseBXJK r1) *)
Hypothesis ERRNS : forall a, rt_cstatic a -> ~ (AsanUbsan.W5B.A.D_defs.ERRNO_A <= a < AsanUbsan.W5B.A.D_defs.ERRNO_A +
  4).
(** the stack budget covers musl's 128 bytes below sp; the cost table is nonnegative *)
Hypothesis FSTK : 128 <= fstk RFOpen.
Hypothesis COSTC : forall O p k name, 0 <= cost_open O p k name.

Local Notation envX := (envAX (St := ubsan_halts.Spec.Prog.PState) Core.ZL2.RtMSpec.gaddr rts
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
  (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                        (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := ubsan_halts.Spec.Prog.PState) RT Core.ZL2.RtMSpec.gaddr
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
                          (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT) (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic
                            rt_flag5 rt_allowB).

Theorem rta_open_AXJK :
  RtM2FileDefsJKB.rta_open_specJK step nexit silent MR RT RtMSpecA.reffA Core.ZL2.RtMSpec.gaddr envX (frameAX (St :=
    ubsan_halts.Spec.Prog.PState)) fstk
    glk2X cost_open.
Proof.
  unfold RtM2FileDefsJKB.rta_open_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm O p k name COST INO LEN.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  cbv beta in PRE. destruct PRE as (A0 & A1 & (CSB & CSF) & P0 & NSL & PK & ACP).
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  set (P := Core.ZL2.RtMSpec.gaddr p) in *.
  assert (TPE : tp = Z_to_bv 64 AsanUbsan.W5B.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  assert (ERRC : AsanUbsan.W5B.A.RT_iface.errno_cell tp = AsanUbsan.W5B.A.D_defs.ERRNO_A) by (rewrite TPE; reflexivity).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  set (usp := bv_unsigned sp) in *.
  assert (L128 : lo + 128 <= usp) by lia.
  assert (SW : AsanUbsan.W5B.A.RT_iface.STACK_WIN = STACK_WIN_X) by reflexivity.
  assert (RSV : RTA_SEGTOP = 0x5ff000) by reflexivity.
  assert (ERV : AsanUbsan.W5B.A.D_defs.ERRNO_A = 0x5fd0ac) by reflexivity.
  assert (SGA : AsanUbsan.W5B.A.RT_iface.SEGTOP_A = 0x5ff000) by reflexivity.
  assert (SH0 : shad 0 = 2147450880) by reflexivity.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; lia).
  (* the path's block is live, below lo *)
  assert (HLP : In (P, k) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { apply INCL. apply in_or_app. left. apply (in_map (oblk Core.ZL2.RtMSpec.gaddr)) in INO. exact INO. }
  pose proof (AsanUbsan.W5B.A.RT_iface.af_live_range RT AF Σ m P k ART0 HLP) as (PP0 & PPN & PPR).
  (* the J pre's path facts from cstr *)
  assert (HB : bytes_at psegs m P (map (Z_to_bv 8) name ++ [Z_to_bv 8 0])).
  { unfold gz_bytes in CSB. rewrite map_app in CSB. exact CSB. }
  assert (HNZ : ~ In (Z_to_bv 8 0) (map (Z_to_bv 8) name)).
  { intros Hin. apply in_map_iff in Hin. destruct Hin as (x & Ex & Hx). rewrite Forall_forall in CSF.
    pose proof (CSF x Hx) as Rx. apply (f_equal bv_unsigned) in Ex.
    rewrite !Z_to_bv_unsigned in Ex. unfold bv_wrap, bv_modulus in Ex. cbn in Ex. rewrite Z.mod_small in Ex by lia.
    rewrite Z.mod_0_l in Ex by lia. lia. }
  assert (LENN : Z.of_nat (length (map (Z_to_bv 8) name)) = rlen name) by (unfold rlen; rewrite length_map; reflexivity).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_got_lib RT AF Σ m ART0) as (_ & GOT).
  destruct (ssp_anyR m) as (g & SG).
  (* open at the J level with its leaf, then the model's answer *)
  change (RtMProg.e_open RtMSpecA.reffA name) with (Core.ZL2.RtMSpec.s_open name). unfold Core.ZL2.RtMSpec.s_open.
  pose proof (@W5E.ImplJAProofs.JM_bind step nexit silent MR RT ubsan_halts.Spec.Prog.PState) as JB. unfold JM_bind_stmt
    in JB.
  eapply JB.
  { apply (W5E.ImplJAProofs.JM_reach step nexit silent MR RT).
    exact (OPNJ Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
             (Asan.Lib.Fcsr0.mkFc fc FRM0) m s P (map (Z_to_bv 8) name) lo A0 ltac:(rewrite A1; reflexivity) HB HNZ NSL
               STK0 L128
             ltac:(rewrite SW; lia) ltac:(rewrite ERRC; exact (W5E.DrvErrnoA.errno_any m)) (ex_intro _ g (conj GOT SG))
               ART0 MI0 TPE
             ltac:(left; rewrite LENN; lia)). }
  intros r s' Σ' ms' ((-> & -> & m' & HR) & LEAF).
  destruct (msys_leafR _ _ _ _ _ LEAF) as (rsp & HDEC & _).
  apply (@JM_ret step nexit silent MR RT ubsan_halts.Spec.Prog.PState _ _ s _ Σ ms').
  (* the bytes frameAX keeps, the owned blocks and the libc cells, off musl's 128 stack bytes and errno *)
  assert (GEN : munch [(usp - 128, usp); (AsanUbsan.W5B.A.D_defs.ERRNO_A, AsanUbsan.W5B.A.D_defs.ERRNO_A + 4)] m m' ->
    wmono psegs m m' ->
            AsanUbsan.W5B.A.RT_iface.ART RT Σ m' -> mem_inv psegs m' -> stk psegs m' lo usp ->
            frameAX (St := ubsan_halts.Spec.Prog.PState) c s s m m' sp [] /\ keeps psegs (fp_of Core.ZL2.RtMSpec.gaddr
              O) m m'
            /\ envAXS (St := ubsan_halts.Spec.Prog.PState) Core.ZL2.RtMSpec.gaddr rts (AsanUbsan.W5B.A.RT_iface.ART RT)
              (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
              (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                 (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m' O sp tp lo).
  { intros MU WM ART' MI' STK'.
    assert (OUTW : forall x : word, (bv_unsigned x < usp - 128 \/ usp <= bv_unsigned x) ->
                     (bv_unsigned x < AsanUbsan.W5B.A.D_defs.ERRNO_A \/ AsanUbsan.W5B.A.D_defs.ERRNO_A + 4 <=
                       bv_unsigned x) -> m' x = m x).
    { intros x H1 H2. apply MU. cbn [outside]. split; [lia| split; [lia| exact I]]. }
    assert (OUTH : forall a, 0 <= a < 2 ^ 64 -> (RTA_SEGTOP <= a < usp - 128 \/ usp <= a) -> m' (wa a) = m (wa a)).
    { intros a Ha H. apply OUTW; rewrite wa_unsigned by exact Ha; lia. }
    split; [split|split].
    - intros a Ha K _. split; [| exact (WM (wa a))].
      destruct K as [CB | [(x & CBx & Hx & ->) | [ST | CELL]]].
      + destruct CB as [Hs | [(q & n & Hin & Hp) | Sl]].
        * apply OUTH; [exact Ha| right; exact Hs].
        * rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (LP0 & LPN). cbn [fst snd] in LP0, LPN.
          assert (HL : In (q, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact
            Hin).
          pose proof (AsanUbsan.W5B.A.RT_iface.af_live_range RT AF Σ m q n ART0 HL) as (_ & _ & PR).
          apply OUTW; rewrite wa_unsigned by exact Ha; lia.
        * apply OUTH; [exact Ha|]. left. unfold rta_ff_size in *. lia.
      + pose proof (shad_lt_top x Hx) as (S1 & S2). apply OUTH; [exact Ha|]. left. lia.
      + destruct ST as (q & n & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (P1 & P2 & HS).
        cbn [fst snd] in P1, P2, HS. pose proof (ERRNS a (HS a Hp)) as NEa.
        apply OUTW; rewrite wa_unsigned by exact Ha; lia.
      + destruct CELL as (iv & Hiv & Hr). unfold ffcellsAX in Hiv. destruct Hiv as [<- | [<- | []]]; cbn [fst snd] in Hr.
        * apply OUTH; [exact Ha|]. left. unfold rta_ff_cls in FFCLS. lia.
        * pose proof (ART_flag_place Σ m (rcX_ff c) ART0 SLOT) as (FL1 & FL2 & _). rewrite <- EFL in FL1, FL2.
          apply OUTH; [exact Ha|]. left. lia.
    - intros a H0 Hlo Hsp Hut H8 _ Z0. apply (RtW5AGlueBX.zshR1_transfer m m' a Z0).
      pose proof (shad_lt_top a ltac:(lia)) as (S1 & S2). pose proof (shad_range a ltac:(lia)) as SR.
      apply OUTH; [exact SR|]. left. lia.
    - intros xw Hx. destruct (RtCloseBXJK.fp_in_A Core.ZL2.RtMSpec.gaddr O (bv_unsigned xw) Hx) as (q & Hq & Hr).
      assert (HL : In (oblk Core.ZL2.RtMSpec.gaddr q) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
      { apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
      pose proof (AsanUbsan.W5B.A.RT_iface.af_live_range RT AF Σ m _ _ ART0 HL) as (_ & PN & PR). unfold oblk in PN, PR.
        cbn [fst snd] in PN, PR.
      split; [| exact (WM xw)].
      apply OUTW; rewrite SW in *; lia.
    - apply (RtW5AGlueBX.envAXS_w5a Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s m m' O
      O sp tp lo Σ Σ GLX
               ART' MI' STK' eq_refl eq_refl eq_refl INCL ND APO).
      apply (W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. pose proof (RtCloseBXJK.LIB_FP_lo _ Ha) as R. apply OUTW;
        lia. }
  destruct r as [e|fd]; cbv beta iota.
  - (* open failed: -1, errno written *)
    destruct HR as (RET & (ART' & MI' & WM & STK' & MU) & _). rewrite ERRC in MU.
    destruct (GEN MU WM ART' MI' STK') as (FRAME & KEEP & ENVS').
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
    unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
    split.
    + exists u0, u1, u2, (Z_to_bv 64 (-1)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (Asan.Lib.Fcsr0.fcv fc'),
      m'.
      split; [reflexivity|]. split; [exact (Asan.Lib.Fcsr0.fc_ok fc')|]. split; [exists Σ; exact ENVS'|]. split; [exact
        FRAME|].
      split; [exact KEEP|]. split; [reflexivity| right; reflexivity].
    + split; [split; [exact ENVS'| split; [pose proof (COSTC O p k name); lia| exact RM1]]| exact CE1].
  - (* opened: the descriptor, in 3..4096 by dec_open *)
    destruct HR as (RET & (ART' & MI' & WM & STK' & MU)).
    pose proof (ubsan_halts.Lib.Decode.dec_plain_Some _ _ _ HDEC) as DP. cbn beta iota in DP. destruct DP as (_ & OK &
      _).
    apply andb_prop in OK as [OK1 OK2]. apply Z.leb_le in OK1. apply Z.leb_le in OK2.
    assert (MU2 : munch [(usp - 128, usp); (AsanUbsan.W5B.A.D_defs.ERRNO_A, AsanUbsan.W5B.A.D_defs.ERRNO_A + 4)] m m').
    { apply (munch_weaken [(usp - 128, usp)] _ m m'); [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    destruct (GEN MU2 WM ART' MI' STK') as (FRAME & KEEP & ENVS').
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
    unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
    split.
    + exists u0, u1, u2, (Z_to_bv 64 fd), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (Asan.Lib.Fcsr0.fcv fc'), m'.
      split; [reflexivity|]. split; [exact (Asan.Lib.Fcsr0.fc_ok fc')|]. split; [exists Σ; exact ENVS'|]. split; [exact
        FRAME|].
      split; [exact KEEP|]. split; [reflexivity| left; lia].
    + split; [split; [exact ENVS'| split; [pose proof (COSTC O p k name); lia| exact RM1]]| exact CE1].
Qed.
End OpenAXJK.
