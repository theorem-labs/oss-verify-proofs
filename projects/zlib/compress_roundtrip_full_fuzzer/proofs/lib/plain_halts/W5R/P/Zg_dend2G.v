(* zlib 1.4 (unit-d           , Z4 at 1.4 on the G forms): mmap-port's            G text with Zg_dend2's 1.4 delta (                      +                 +                        ). *)
(** * W5R.P.Zg_dend2G — deflateEnd at every deflateInit2 geometry (mmap-port,           ; geometry pin, the
      deflateEnd family; generated from unit-d's Zg_dend2 by                        )

    [deflateEnd_drep2G]: Zg_dend2's walk with the five blocks at the state's sizes ([zd_blocksG b L WSz HSz LBz]: the
    pending buffer 4 * LBz, the head 2 * HSz, prev and the window 2 * WSz, the state 5968), the rep DREPqG with
    dszG d WSz HSz LBz.  The frees, the status check and the post are Zg_dend2's.  NEW. *)


(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Private Buffers Segment.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.SysStep asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Decode asan_agrees.Lib.Arr asan_agrees.Lib.FP plain_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocTree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.STree asan_agrees.Spec.Malloc asan_agrees.Spec.Monad asan_agrees.Spec.Stdio asan_agrees.Spec.ZApi asan_agrees.Spec.ZHarness plain_halts.Spec.ZInst asan_agrees.Spec.ZTarget plain_halts.Spec.Target asan_agrees.Spec.Driver plain_halts.Spec.Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Printf_lib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Printf_stdio_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Driver_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Printf_pieces.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Deflate asan_agrees.Z.HarnessSmall asan_agrees.Z.ZApiInst asan_agrees.Z.DeflateTaintRel plain_halts.Z.ZTaint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* w5-carry: psegs is the header's Local Notation (the round-trip image) *)
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.

Lemma agree_on_hpres : forall LB SP m m' lo hi, rheap_pres LB SP m m' -> 0 <= lo -> hi <= 2^64 ->
  (forall a, lo <= a < hi -> rclient_addr LB SP a) -> agree_on lo hi m m'.
Proof. intros LB SP m m' lo hi H H0 H1 HC a Ha. apply H; [lia| apply HC; exact Ha]. Qed.

Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

Definition deflateEnd_post2 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (lo B : Z) (canary : word) (m : mem) (rc : Z)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint rc
    /\ Buffers.released (rw_cells psegs m' S) CB.

(** the five blocks at the state's sizes (Z_zrd.zd_blocks fixes the four buffers at 65536 bytes) *)
Definition zd_blocksG (b : bptr * bptr * bptr * bptr * bptr) (L : dlay) (WSz HSz LBz : Z) : list block :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, dl_Ab L, LBz * 4); (hp, dl_Ah L, HSz * 2); (pp, dl_Ap L, WSz * 2); (wp, dl_Aw L, WSz * 2); (sp, dl_As L, 5968)].

Section DEND.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.

  Definition Z_DEFLATEEND_A : Z := (symaddr Symbols.Plain.s_deflateEnd).

  Lemma dend_zfree : forall {A : Type} (K : unit -> M PState A) (POST : A -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LBc : list block) (p : bptr) (Ab n lo B : Z) (errv : word),
    RHEAP s LBc m -> In (p, Ab, n) LBc ->
    rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RFREE_STACK ->
    rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m -> tp = Z_to_bv 64 RATP ->
    a1 = wz Ab ->
    (forall (s' : PState) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' (errno_addr tp) [C4 errv] -> rauxv_ok m' B ->
       rheap_pres (lb_remove p LBc) (bv_unsigned sp) m m' -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
       RHEAP s' (lb_remove p LBc) m' ->
       implM psegs (K tt) s' POST
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implM psegs (bind lops (lib_free lops (Some p)) K) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ZCFREE) fc None m (seg_rom psegs)).
  Proof.
    intros until errv. intros HP HIN AUX SPB STK CEIL LOSP ERRC MI TP -> KONT.
    cbn [bind lops Target.ops lib_free].
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold implM. iprefix. unfold Z_ZCFREE. zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s POST msx) end.
    eapply implM_bind.
    { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s LBc p Ab n lo B errv);
        [ exact HP | exact HIN | exact AUX | exact SPB | exact STK | exact CEIL | exact LOSP | exact ERRC | exact MI | exact TP | reflexivity ]. }
    cbv beta. intros [] s' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR' & EFA' & ESO' & HP').
    exact (KONT s' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' MI' ST' ERR' AUX' HPR' EFA' ESO' HP').
  Qed.

  Lemma dend_zfree_last : forall (POST : unit -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LBc : list block) (p : bptr) (Ab n lo B : Z) (errv : word),
    RHEAP s LBc m -> In (p, Ab, n) LBc ->
    rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RFREE_STACK ->
    rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m -> tp = Z_to_bv 64 RATP ->
    a1 = wz Ab ->
    (forall (s' : PState) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' (errno_addr tp) [C4 errv] -> rauxv_ok m' B ->
       rheap_pres (lb_remove p LBc) (bv_unsigned sp) m m' -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
       RHEAP s' (lb_remove p LBc) m' ->
       evt psegs (POST tt s')
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implM psegs (lib_free lops (Some p)) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ZCFREE) fc None m (seg_rom psegs)).
  Proof.
    intros until errv. intros HP HIN AUX SPB STK CEIL LOSP ERRC MI TP -> KONT.
    cbn [lops Target.ops lib_free].
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold implM. iprefix. unfold Z_ZCFREE. zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s POST msx) end.
    eapply implM_post_evt.
    { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s LBc p Ab n lo B errv);
        [ exact HP | exact HIN | exact AUX | exact SPB | exact STK | exact CEIL | exact LOSP | exact ERRC | exact MI | exact TP | reflexivity ]. }
    intros [] s' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR' & EFA' & ESO' & HP').
    exact (KONT s' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' MI' ST' ERR' AUX' HPR' EFA' ESO' HP').
  Qed.

  Ltac tr_up HPR H Hn :=
    pose proof (Z_dview.rw_cells_agree _ _ _ _ H ltac:(eapply (agree_on_hpres _ _ _ _ _ _ HPR); [lia| cbn; lia| intros ?a ?Ha; cbn in Ha; left; lia])) as Hn.
  Ltac tr_st HPR H Hn blk :=
    pose proof (Z_dview.rw_cells_agree _ _ _ _ H ltac:(eapply (agree_on_hpres _ _ _ _ _ _ HPR); [lia| cbn; lia
      | intros ?a ?Ha; cbn in Ha; right; right; exists blk; split; [cbn; tauto| cbn; lia]])) as Hn.

  Theorem deflateEnd_drep2G : forall (L : dlay) (WSz HSz LBz : Z) (d : deflate_state) (z : zstrm)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (b : bptr * bptr * bptr * bptr * bptr)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
    lx_env m s (zd_blocksG b L WSz HSz LBz) LB sp tp B lo errv canary ->
    rw_cells psegs m (dl_S L) (zs_pub ni ai ti no ao to p1 p2) ->
    DREPqG m L d z -> dszG d WSz HSz LBz ->
    deflateStateCheck d = false ->
    strm_in_frame sp (dl_S L) B ->
    lo <= bv_unsigned sp - Z_DEFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
    frm0 fc ->
    a0 = wz (dl_S L) ->
    implM psegs (deflate_end lops b) s
          (deflateEnd_post2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB (dl_S L) lo B canary m (if ds_status d =? BUSY_STATE then Z_DATA_ERROR else Z_OK))
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz Z_DEFLATEEND_A) fc None m (seg_rom psegs)).
  Proof using CE__ RN__ FREE HND HBR HFRAME.
    intros until canary. intros ENV PUB (ZQ & ST) SZ CHK SIF LOSP SP16 FRM ->.
    destruct b as [[[[bs bw] bpv] bh] bb]. unfold zd_blocksG in ENV. cbn [deflate_end].
    pose proof (stg_lay _ _ _ _ ST) as LAY. pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as GRNG. pose proof SZ as (SZw & SZh & SZl).
    pose proof ENV as (HP & _ & _ & _ & _ & AUX & SPB & B63 & STK & CEIL & GLO & ERRC & TP & MI).
    destruct ZQ as (p3 & resv & ZQ). unfold zs_priv_cells in ZQ.
    destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. destruct GA as (h1 & h2 & h3 & h4 & h5 & GA). unfold dsA_cells in GA.
    lay_openG LAY.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.

    assert (BEL : dl_As L + 5968 <= lo /\ dl_Aw L + WSz * 2 <= lo /\ dl_Ap L + WSz * 2 <= lo /\ dl_Ah L + HSz * 2 <= lo /\ dl_Ab L + LBz * 4 <= lo).
    { pose proof (fun b Hb => HBR _ _ _ b HP (in_or_app _ _ b (or_introl Hb))) as BR.
      pose proof (BR (bs, dl_As L, 5968) ltac:(cbn; tauto)) as (_ & _ & _ & X1 & _).
      pose proof (BR (bw, dl_Aw L, (WSz * 2)) ltac:(cbn; tauto)) as (_ & _ & _ & X2 & _).
      pose proof (BR (bpv, dl_Ap L, (WSz * 2)) ltac:(cbn; tauto)) as (_ & _ & _ & X3 & _).
      pose proof (BR (bh, dl_Ah L, (HSz * 2)) ltac:(cbn; tauto)) as (_ & _ & _ & X4 & _).
      pose proof (BR (bb, dl_Ab L, (LBz * 4)) ltac:(cbn; tauto)) as (_ & _ & _ & X5 & _).
      cbn [blk_addr blk_size fst snd] in *. lia. }
    destruct BEL as (Bs & Bw & Bp & Bh & Bb).
    subst tp. unfold errno_addr in ERRC.
    unfold Z_DEFLATEEND_STACK, RFREE_STACK in LOSP. unfold strm_in_frame, ZS_SIZEOF in SIF.
    pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUb : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
    assert (EUh : bv_unsigned (wz (dl_Ah L)) = dl_Ah L) by (apply unsigned_lit; lia).
    assert (EUp : bv_unsigned (wz (dl_Ap L)) = dl_Ap L) by (apply unsigned_lit; lia).
    assert (EUw : bv_unsigned (wz (dl_Aw L)) = dl_Aw L) by (apply unsigned_lit; lia).
    unfold implM. iprefix. unfold Z_DEFLATEEND_A.
    zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. if_false.
    carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep. zstep. if_false.
    zstep. zstep.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (evt_cut psegs (fun ms' => exists a4' a5' : word,
        ms' = MS (mkR ra (wz (bv_unsigned sp + -32)) gp (MallocRep.wz RATP) t0 t1 t2 (sx32 (wz (ds_status d))) s1 (wz (dl_S L)) (wz (dl_As L))
                      (wz (-2)) (wz Z_ZCFREE) a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s_deflateEnd + 0x5c)%Z)) fc None mm (seg_rom psegs))) end.
    { pose proof (state_check_cases d CHK) as CS. cbv zeta in CS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        let bs := eval vm_compute in (option.default [] (image_bytes psegs (symaddr (Symbols.Plain.Sec.s_rodata + 0x3a0)%Z) 8)) in
        assert (MASK : ro_cells psegs mm (symaddr (Symbols.Plain.Sec.s_rodata + 0x3a0)%Z) [CB (length bs) bs])
          by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
      cbn [length] in MASK.
      destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
      - zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
    intros ms' (a4' & a5' & ->).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    unfold Z_ZCALLOC, Z_ZCFREE in ZQ.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ENV1 : lx_env mm s [(bb, dl_Ab L, (LBz * 4)); (bh, dl_Ah L, (HSz * 2)); (bpv, dl_Ap L, (WSz * 2)); (bw, dl_Aw L, (WSz * 2)); (bs, dl_As L, 5968)] LB
                       (wz (bv_unsigned sp + -32)) (MallocRep.wz RATP) B lo errv canary) end.
    { eapply (lx_env_munch [(lo, bv_unsigned sp)] m _); [exact HFRAME| exact ENV| exact MU| exact WM| assumption| rewrite E32; exact STK| rewrite E32; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. unfold GLOBALS_TOP in GLO. split; [lia| exact I]. }
    assert (LBR : forall bx, In bx LB -> blk_addr bx + blk_size bx <= lo).
    { intros bx Hb. pose proof (HBR _ _ _ bx HP (in_or_app _ _ bx (or_intror Hb))) as (_ & _ & _ & X1 & _). lia. }
    assert (PR0 : lx_pres LB (bv_unsigned sp) [(dl_S L, dl_S L + 112)] m m0).
    { eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [outside fst snd]; (split; [|exact I]).
      - lia.
      - specialize (LBR bx Hb). lia.
      - unfold GLOBALS_TOP in GLO. lia. }

    zstep. zstep. zstep. if_false. zstep. zstep. zstep.
    apply evt_done.
    replace (ret_pc (wz Z_ZCFREE)) with (wz Z_ZCFREE) by (symmetry; unfold Z_ZCFREE; rpc).
    pose proof ENV1 as (HP1 & _ & _ & _ & _ & AUX1 & SPB1 & _ & STK1 & _ & _ & ERR1 & _ & MI1). rewrite E32 in STK1.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm s (deflateEnd_post2 ra sp gp (MallocRep.wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB (dl_S L) lo B canary m (if ds_status d =? BUSY_STATE then Z_DATA_ERROR else Z_OK)) msx) end.
    eapply (dend_zfree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ s _ bb (dl_Ab L) (LBz * 4) lo B errv);
      [ exact HP1 | left; reflexivity | exact AUX1 | rewrite E32; lia | rewrite E32; exact STK1 | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERR1 | exact MI1
      | reflexivity | reflexivity | ].
    intros s1' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1 MIa STa ERRa AUXa HPRa EFAa ESOa HPa.
    rewrite (lb_remove_head bb _ _ _ (HND _ _ _ HP1)) in HPRa, HPa. rewrite E32 in HPRa, STa.
    assert (ENVa : lx_env m1 s1' [(bh, dl_Ah L, (HSz * 2)); (bpv, dl_Ap L, (WSz * 2)); (bw, dl_Aw L, (WSz * 2)); (bs, dl_As L, 5968)] LB (wz (bv_unsigned sp + -32)) (MallocRep.wz RATP) B lo errv canary).
    { eapply (lx_env_heap m0 m1 s s1'); [exact ENV1| rewrite E32; eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; do 4 right; exact Hb]| exact HPa| exact MIa
        | rewrite E32; exact STa| exact ERRa| exact AUXa]. }
    assert (PRa : lx_pres LB (bv_unsigned sp) [(dl_S L, dl_S L + 112)] m m1).
    { eapply lx_pres_trans; [exact PR0|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; do 4 right; exact Hb]. }
    tr_st HPRa GA GAa (bs, dl_As L, 5968). tr_up HPRa ZQ ZQa. tr_up HPRa PUB PUBa. tr_up HPRa FR FRa.
    clear GA ZQ PUB FR.
    replace (ret_pc (wz (symaddr (Symbols.Plain.s_deflateEnd + 0x74)%Z))) with (wz (symaddr (Symbols.Plain.s_deflateEnd + 0x74)%Z)) by (symmetry; rpc).
    pose proof (munch_refl [] m1) as MUa. pose proof (wmono_refl psegs m1) as WMa.
    unfold implM. iprefix.
    zstep. zstep. zstep.

    zstep. zstep. if_false. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm s1' (deflateEnd_post2 ra sp gp (MallocRep.wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB (dl_S L) lo B canary m (if ds_status d =? BUSY_STATE then Z_DATA_ERROR else Z_OK)) msx) end.
    eapply (dend_zfree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ s1' _ bh (dl_Ah L) (HSz * 2) lo B errv);
      [ exact HPa | left; reflexivity | exact AUXa | rewrite E32; lia | rewrite E32; exact STa | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERRa | exact MIa
      | reflexivity | reflexivity | ].
    intros s2' v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 m2 MIb STb ERRb AUXb HPRb EFAb ESOb HPb.
    rewrite (lb_remove_head bh _ _ _ (HND _ _ _ HPa)) in HPRb, HPb. rewrite E32 in HPRb, STb.
    assert (ENVb : lx_env m2 s2' [(bpv, dl_Ap L, (WSz * 2)); (bw, dl_Aw L, (WSz * 2)); (bs, dl_As L, 5968)] LB (wz (bv_unsigned sp + -32)) (MallocRep.wz RATP) B lo errv canary).
    { eapply (lx_env_heap m1 m2 s1' s2'); [exact ENVa| rewrite E32; eapply rheap_pres_weaken; [exact HPRb| lia| intros bx Hb; do 3 right; exact Hb]| exact HPb| exact MIb
        | rewrite E32; exact STb| exact ERRb| exact AUXb]. }
    assert (PRb : lx_pres LB (bv_unsigned sp) [(dl_S L, dl_S L + 112)] m m2).
    { eapply lx_pres_trans; [exact PRa|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRb| lia| intros bx Hb; do 3 right; exact Hb]. }
    tr_st HPRb GAa GAb (bs, dl_As L, 5968). tr_up HPRb ZQa ZQb. tr_up HPRb PUBa PUBb. tr_up HPRb FRa FRb.
    clear GAa ZQa PUBa FRa.
    replace (ret_pc (wz (symaddr (Symbols.Plain.s_deflateEnd + 0x94)%Z))) with (wz (symaddr (Symbols.Plain.s_deflateEnd + 0x94)%Z)) by (symmetry; rpc).
    pose proof (munch_refl [] m2) as MUb. pose proof (wmono_refl psegs m2) as WMb.
    unfold implM. iprefix.
    zstep. zstep. zstep.

    zstep. zstep. if_false. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm s2' (deflateEnd_post2 ra sp gp (MallocRep.wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB (dl_S L) lo B canary m (if ds_status d =? BUSY_STATE then Z_DATA_ERROR else Z_OK)) msx) end.
    eapply (dend_zfree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ s2' _ bpv (dl_Ap L) (WSz * 2) lo B errv);
      [ exact HPb | left; reflexivity | exact AUXb | rewrite E32; lia | rewrite E32; exact STb | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERRb | exact MIb
      | reflexivity | reflexivity | ].
    intros s3' w0 w1 w2 d0 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 m3 MIc STc ERRc AUXc HPRc EFAc ESOc HPc.
    rewrite (lb_remove_head bpv _ _ _ (HND _ _ _ HPb)) in HPRc, HPc. rewrite E32 in HPRc, STc.
    assert (ENVc : lx_env m3 s3' [(bw, dl_Aw L, (WSz * 2)); (bs, dl_As L, 5968)] LB (wz (bv_unsigned sp + -32)) (MallocRep.wz RATP) B lo errv canary).
    { eapply (lx_env_heap m2 m3 s2' s3'); [exact ENVb| rewrite E32; eapply rheap_pres_weaken; [exact HPRc| lia| intros bx Hb; do 2 right; exact Hb]| exact HPc| exact MIc
        | rewrite E32; exact STc| exact ERRc| exact AUXc]. }
    assert (PRc : lx_pres LB (bv_unsigned sp) [(dl_S L, dl_S L + 112)] m m3).
    { eapply lx_pres_trans; [exact PRb|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRc| lia| intros bx Hb; do 2 right; exact Hb]. }
    tr_st HPRc GAb GAc (bs, dl_As L, 5968). tr_up HPRc ZQb ZQc. tr_up HPRc PUBb PUBc. tr_up HPRc FRb FRc.
    clear GAb ZQb PUBb FRb.
    replace (ret_pc (wz (symaddr (Symbols.Plain.s_deflateEnd + 0xb4)%Z))) with (wz (symaddr (Symbols.Plain.s_deflateEnd + 0xb4)%Z)) by (symmetry; rpc).
    pose proof (munch_refl [] m3) as MUc. pose proof (wmono_refl psegs m3) as WMc.
    unfold implM. iprefix.
    zstep. zstep. zstep.

    zstep. zstep. if_false. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm s3' (deflateEnd_post2 ra sp gp (MallocRep.wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB (dl_S L) lo B canary m (if ds_status d =? BUSY_STATE then Z_DATA_ERROR else Z_OK)) msx) end.
    eapply (dend_zfree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ s3' _ bw (dl_Aw L) (WSz * 2) lo B errv);
      [ exact HPc | left; reflexivity | exact AUXc | rewrite E32; lia | rewrite E32; exact STc | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERRc | exact MIc
      | reflexivity | reflexivity | ].
    intros s4' x0 x1 x2 e0 e1 e2 e3 e4 e5 e6 e7 x3 x4 x5 x6 m4 MId STd ERRd AUXd HPRd EFAd ESOd HPd.
    rewrite (lb_remove_head bw _ _ _ (HND _ _ _ HPc)) in HPRd, HPd. rewrite E32 in HPRd, STd.
    assert (ENVd : lx_env m4 s4' [(bs, dl_As L, 5968)] LB (wz (bv_unsigned sp + -32)) (MallocRep.wz RATP) B lo errv canary).
    { eapply (lx_env_heap m3 m4 s3' s4'); [exact ENVc| rewrite E32; eapply rheap_pres_weaken; [exact HPRd| lia| intros bx Hb; do 1 right; exact Hb]| exact HPd| exact MId
        | rewrite E32; exact STd| exact ERRd| exact AUXd]. }
    assert (PRd : lx_pres LB (bv_unsigned sp) [(dl_S L, dl_S L + 112)] m m4).
    { eapply lx_pres_trans; [exact PRc|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRd| lia| intros bx Hb; do 1 right; exact Hb]. }
    tr_st HPRd GAc GAd (bs, dl_As L, 5968). tr_up HPRd ZQc ZQd. tr_up HPRd PUBc PUBd. tr_up HPRd FRc FRd.
    clear GAc ZQc PUBc FRc.
    replace (ret_pc (wz (symaddr (Symbols.Plain.s_deflateEnd + 0xd4)%Z))) with (wz (symaddr (Symbols.Plain.s_deflateEnd + 0xd4)%Z)) by (symmetry; rpc).
    pose proof (munch_refl [] m4) as MUd. pose proof (wmono_refl psegs m4) as WMd.
    unfold implM. iprefix.
    zstep. zstep. zstep.

    zstep. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM psegs tm s4' (deflateEnd_post2 ra sp gp (MallocRep.wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB (dl_S L) lo B canary m (if ds_status d =? BUSY_STATE then Z_DATA_ERROR else Z_OK)) msx) end.
    eapply (dend_zfree_last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ s4' _ bs (dl_As L) 5968 lo B errv);
      [ exact HPd | left; reflexivity | exact AUXd | rewrite E32; lia | rewrite E32; exact STd | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERRd | exact MId
      | reflexivity | reflexivity | ].
    intros s5' y0 y1 y2 f0 f1 f2 f3 f4 f5 f6 f7 y3 y4 y5 y6 m5 MIe STe ERRe AUXe HPRe EFAe ESOe HPe.
    rewrite (lb_remove_head bs _ _ _ (HND _ _ _ HPd)) in HPRe, HPe. rewrite E32 in HPRe, STe.
    assert (ENVe : lx_env m5 s5' [] LB (wz (bv_unsigned sp + -32)) (MallocRep.wz RATP) B lo errv canary).
    { eapply (lx_env_heap m4 m5 s4' s5'); [exact ENVd| rewrite E32; eapply rheap_pres_weaken; [exact HPRe| lia| intros bx Hb; exact Hb]| exact HPe| exact MIe
        | rewrite E32; exact STe| exact ERRe| exact AUXe]. }
    assert (PRe : lx_pres LB (bv_unsigned sp) [(dl_S L, dl_S L + 112)] m m5).
    { eapply lx_pres_trans; [exact PRd|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRe| lia| intros bx Hb; exact Hb]. }
    tr_up HPRe ZQd ZQe. tr_up HPRe PUBd PUBe. tr_up HPRe FRd FRe.
    clear GAd ZQd PUBd FRd.
    replace (ret_pc (wz (symaddr (Symbols.Plain.s_deflateEnd + 0xf0)%Z))) with (wz (symaddr (Symbols.Plain.s_deflateEnd + 0xf0)%Z)) by (symmetry; rpc).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112)] m5) as MUe. pose proof (wmono_refl psegs m5) as WMe.
    unfold zs_pub in PUBe.
    zstep. change (Z_to_le_bytes 8 0) with (le8 (wz 0)); mem_after_store.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (evt_cut psegs (fun ms' => exists a0' : word,
        ms' = MS (mkR (wz (symaddr (Symbols.Plain.s_deflateEnd + 0xf0)%Z)) (wz (bv_unsigned sp + -32)) gp (MallocRep.wz RATP) y0 y1 y2 (sx32 (wz (ds_status d))) (wz (dl_S L)) a0' f1
                      (wint (if ds_status d =? BUSY_STATE then Z_DATA_ERROR else Z_OK)) f3 f4 f5 f6 f7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6) F (wz (symaddr (Symbols.Plain.s_deflateEnd + 0x104)%Z)) fc None mm (seg_rom psegs))) end.
    { pose proof (state_check_cases d CHK) as CS. cbv zeta in CS. unfold BUSY_STATE, Z_DATA_ERROR, Z_OK, wint.
      destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E;
        zstep; zstep; zstep; zstep; apply evt_done; eexists; cbn [Z.eqb Pos.eqb Z.modulo Z.pos_div_eucl Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.leb Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.add Z.opp Z.pos_sub Z.succ_double Z.double Z.pred_double];
        first [reflexivity | do 2 f_equal; apply Z_to_bv_eqm; reflexivity | match goal with |- ?g => idtac "DENDCUT" g; fail end]. }
    intros ms' (a0' & ->).
    zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FRe STe (bv_unsigned sp).
    assert (ENVf : lx_env m6 s5' [] LB sp (MallocRep.wz RATP) B lo errv canary).
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112)] m5 m6); [exact HFRAME| exact ENVe| exact MUe| exact WMe| exact MIe| exact STe| exact SPB| |].
      - constructor; [left; cbn [fst]; lia| constructor; [left; cbn [fst]; lia| constructor]].
      - intros a Ha. cbn [outside fst snd]. unfold GLOBALS_TOP in GLO. split; [lia| split; [lia| exact I]]. }
    assert (PRf : lx_pres LB (bv_unsigned sp) [(dl_S L, dl_S L + 112)] m m6).
    { eapply lx_pres_trans; [exact PRe|]. eapply lx_pres_of_munch; [exact MUe| exact WMe|].
      intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; cbn [outside fst snd]; (split; [|split; [|exact I]]); try lia.
      all: try (specialize (LBR bx Hb); lia).
      all: unfold GLOBALS_TOP in GLO; lia. }
    apply evt_done. unfold deflateEnd_post2.
    do 15 eexists. exists F, fc, m6.
    split; [reflexivity|].
    split; [|split; [reflexivity|]].
    - unfold lx_post_env. split; [exists errv; exact ENVf|]. split; [exact FRM|]. split; [exact PRf|].
      split; [rewrite ESOe, ESOd, ESOc, ESOb, ESOa; reflexivity| rewrite EFAe, EFAd, EFAc, EFAb, EFAa; reflexivity].
    - assert (ALL : rw_cells psegs m6 (dl_S L) (zs_pub ni ai ti no ao to p1 p2 ++
                      [C8 (wz (msg_ptr (zs_msg z))); C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz (zs_data_type z)); (* W5R edit: were        /        *) CB 4 p3; C8 (wz (zs_adler z)); C8 resv])).
      { apply rw_cells_app. split; [exact PUBe| exact ZQe]. }
      destruct (rw_cells_forget psegs m6 _ _ ALL) as (j & Hj). exists j. exact Hj.
  Qed.

End DEND.
End WithCeiling0.
