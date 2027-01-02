(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                 md5                                  *)
(* mmap-port             the W5U 1.4 Z_dendk from the cvm 1.4 tactic text (carry7         ;                            ): deflateEnd pcs +0x1028 into the round-trip image, W5U MallocU / Printf_pieces homes, no KReplay; replaces          's replay text, whose deflateEnd_rawK failed at Qed. *)
(* w5u-carry (       ): U/Z_dendk.v, source md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocRep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocTree OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Startup_glue Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Exit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Printf_lib OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Printf_stdio_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Driver_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Drv_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Printf_pieces OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dreset.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_bt16.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Deflate HarnessSmall ZApiInst DeflateTaintRel ZTaint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
(* kr_t_Z_dendk: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* w5u-carry: usegs is the header's Local Notation (the round trip's UBSan image) *)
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

Definition oblk (o : option bptr) (A n : Z) : list block := match o with Some p => [(p, A, n)] | None => [] end.
Definition oadr (o : option bptr) (A : Z) : Z := match o with Some _ => A | None => 0 end.

Lemma land7_of_mod8' : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
Proof using.
  intros a Ha. replace 7 with (Z.ones 3) by reflexivity. rewrite Z.land_ones by lia. replace (2^3) with 8 by reflexivity. exact Ha.
Qed.
Ltac al8m X := rewrite (land7_of_mod8' X) by (Z.div_mod_to_equations; lia).

Section DENDK.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.

  Ltac tr_up HPR H Hn :=
    pose proof (U.Z_dview.rw_cells_agree _ _ _ _ H ltac:(eapply (agree_on_hpres _ _ _ _ _ _ HPR); [lia| cbn; lia| intros ?a ?Ha; cbn in Ha; left; lia])) as Hn.
  Ltac tr_st HPR H Hn blk :=
    pose proof (U.Z_dview.rw_cells_agree _ _ _ _ H ltac:(eapply (agree_on_hpres _ _ _ _ _ _ HPR); [lia| cbn; lia
      | intros ?a ?Ha; cbn in Ha; right; right; exists blk; split; [first [left; reflexivity | apply in_or_app; left; apply in_or_app; right; left; reflexivity]| cbn; lia]])) as Hn.

  Section Walk.
  Context {A : Type}.
  Variable K : M PState A.
  Variable POST : A -> PState -> machine_state -> Prop.
  Variables (S As Ab Ah Ap Aw : Z) (bs : bptr) (sx : deflate_state).
  Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word).
  Variables (pPO pGZ : word) (h1 h2 h3 h4 h5 : list byte).
  Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
  Variables (m : mem) (s : PState) (LB : list block) (lo B : Z) (errv canary : word).
  Variable junk : list byte.
  Notation tp := (MallocRep.wz RATP).
  Notation X := [(S, S + 112)].
  Notation SP32 := (wz (bv_unsigned sp + -32)).

  Hypothesis ST666 : ds_status sx = 666.
  Hypothesis SIF : strm_in_frame sp S B.
  Hypothesis LOSP : lo <= bv_unsigned sp - Z_DEFLATEEND_STACK.
  Hypothesis CEIL : alloc_ceiling <= lo.
  Hypothesis GLO : GLOBALS_TOP <= lo.
  Hypothesis RAS : 0 < As /\ As + 5968 <= lo.

  Hypothesis ALAS : As mod 16 = 0.

  Hypothesis KONT : forall (s' : PState) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    lx_env m' s' [] LB sp tp B lo errv canary ->
    lx_pres LB (bv_unsigned sp) X m m' -> ps_so s' = ps_so s -> ps_fa s' = ps_fa s ->
    rw_cells usegs m' S (zs_raw 0 ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    implM usegs K s' POST
      (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F (ret_pc ra) fc None m' (seg_rom usegs)).

  Local Notation "x ;;- k" := (bind lops x (fun _ => k)) (at level 62, right associativity).

  Definition DK (ob oh op ow : option bptr) (OW : list block) (sk : PState) (mk : mem) : Prop :=
    lx_env mk sk (OW ++ [(bs, As, 5968)]) LB SP32 tp B lo errv canary
    /\ lx_pres LB (bv_unsigned sp) X m mk /\ ps_so sk = ps_so s /\ ps_fa sk = ps_fa s
    /\ rw_cells usegs mk S (zs_raw As ni ai ti no ao to p1 p2 msg opq dt p3 adl resv)
    /\ rw_cells usegs mk As (dsA_raw (wz S) (wz (oadr ob Ab)) pPO pGZ (wz (oadr ow Aw)) (wz (oadr op Ap)) (wz (oadr oh Ah)) sx h1 h2 h3 h4 h5)
    /\ rw_cells usegs mk (bv_unsigned sp + -32) [CB 8 (firstn 8 (firstn 16 (firstn 24 junk))); C8 s1; C8 s0; C8 ra].

  

  

  

  
  Lemma dk_site5 : forall (ob oh op ow : option bptr) (sk : PState) (mk : mem) (ra' t0' t1' t2' a2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    DK ob oh op ow [] sk mk -> B < 2^63 ->
    implM usegs (lib_free lops (Some bs) ;;- K) sk POST
      (MS (mkR ra' SP32 gp tp t0' t1' t2' (wz 666) (wz S) (wz S) (wz As) a2' (wz Z_ZCFREE) a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0x11c)%Z)) fc None mk (seg_rom usegs)).
  Proof.
    intros ob oh op ow sk mk ra' t0' t1' t2' a2' a4' a5' a6' a7' t3' t4' t5' t6' (ENV & PR & ESO & EFA & ZS & _ & FR) B63.
    cbn [app] in ENV.
    pose proof ENV as (HP & _ & _ & _ & _ & AUX & SPB & _ & STK & _ & _ & ERRC & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold Z_DEFLATEEND_STACK, RFREE_STACK in LOSP. unfold strm_in_frame, ZS_SIZEOF in SIF.
    assert (E32 : bv_unsigned SP32 = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    rewrite E32 in STK, SPB. unfold errno_addr in ERRC.
    unfold zs_raw, zs_pub in ZS. cbn [app] in ZS.
    pose proof (munch_refl [] mk) as MU. pose proof (wmono_refl usegs mk) as WM.
    unfold implM. iprefix.
    zstep. zstep. zstep. zstep.
    apply evt_done.
    replace (ret_pc (wz Z_ZCFREE)) with (wz Z_ZCFREE) by (symmetry; unfold Z_ZCFREE; rpc).
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm sk POST msx) end.
    eapply (dend_zfree FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ sk _ bs As 5968 lo B errv);
      [ exact HP | left; reflexivity | exact AUX | rewrite E32; exact SPB | rewrite E32; exact STK | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERRC | exact MI
      | reflexivity | reflexivity | ].
    intros s5' y0 y1 y2 f0 f1 f2 f3 f4 f5 f6 f7 y3 y4 y5 y6 m5 MIe STe ERRe AUXe HPRe EFAe ESOe HPe.
    rewrite (lb_remove_head bs _ _ _ (HND _ _ _ HP)) in HPRe, HPe. rewrite E32 in HPRe, STe.
    assert (ENVe : lx_env m5 s5' [] LB SP32 tp B lo errv canary).
    { eapply (lx_env_heap mk m5 sk s5'); [exact ENV| rewrite E32; exact HPRe| exact HPe| exact MIe| rewrite E32; exact STe| exact ERRe| exact AUXe]. }
    assert (PRe : lx_pres LB (bv_unsigned sp) X m m5).
    { eapply lx_pres_trans; [exact PR|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRe| lia| intros bx Hb; exact Hb]. }
    tr_up HPRe ZS ZSe. tr_up HPRe FR FRe. clear ZS FR.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0x12c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0x12c)%Z)) by (symmetry; rpc).
    pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m5) as MUe. pose proof (wmono_refl usegs m5) as WMe.
    unfold implM. iprefix.
    zstep. change (Z_to_le_bytes 8 0) with (le8 (wz 0)); mem_after_store.
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep.
    release_frame FRe STe (bv_unsigned sp).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s5' POST msx) end.
    lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ENVf : lx_env mm s5' [] LB sp tp B lo errv canary) end.
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m5 _); [exact HFRAME| exact ENVe| exact MUe| exact WMe| eassumption| exact STe| lia| |].
      - constructor; [left; cbn [fst]; lia| constructor; [left; cbn [fst]; lia| constructor]].
      - intros a Ha. cbn [outside fst snd]. unfold GLOBALS_TOP in GLO. split; [lia| split; [lia| exact I]]. }
    change (Z.land (Z.land (Z.b2z (0 <? 553) + -1) 18446744073709551615) 18446744073709551613) with 0.
    eapply KONT; [exact ENVf| | rewrite ESOe; exact ESO| rewrite EFAe; exact EFA| unfold zs_raw, zs_pub; cbn [app]; exact ZSe].
    eapply lx_pres_trans; [exact PRe|]. eapply lx_pres_of_munch; [exact MUe| exact WMe|].
    assert (LBR : forall bx, In bx LB -> blk_addr bx + blk_size bx <= lo).
    { intros bx Hb. pose proof (HBR _ _ _ bx HPe Hb) as (_ & _ & _ & X1 & _). lia. }
    intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; cbn [outside fst snd]; (split; [|split; [|exact I]]); try lia.
    all: try (specialize (LBR bx Hb); lia).
    all: unfold GLOBALS_TOP in GLO; lia.
  Qed.

  Lemma dk_site4 : forall (ob oh op ow : option bptr) (sk : PState) (mk : mem) (ra' a1' a3' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    DK ob oh op ow (oblk ow Aw 65536) sk mk -> B < 2^63 ->
    implM usegs (lib_free lops ow ;;- lib_free lops (Some bs) ;;- K) sk POST
      (MS (mkR ra' SP32 gp tp t0' t1' t2' (wz 666) (wz S) (wz S) a1' (wz As) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0xfc)%Z)) fc None mk (seg_rom usegs)).
  Proof.
    intros ob oh op ow sk mk ra' a1' a3' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' (ENV & PR & ESO & EFA & ZS & GA & FR) B63.
    pose proof ENV as (HP & _ & _ & _ & _ & AUX & SPB & _ & STK & _ & _ & ERRC & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold Z_DEFLATEEND_STACK, RFREE_STACK in LOSP. unfold strm_in_frame, ZS_SIZEOF in SIF.
    assert (E32 : bv_unsigned SP32 = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    rewrite E32 in STK, SPB. unfold errno_addr in ERRC.
    pose proof (munch_refl [] mk) as MU. pose proof (wmono_refl usegs mk) as WM.
    destruct ow as [pb|].
    -
      cbn [oadr oblk app] in HP, ENV, GA.
      pose proof (HBR _ _ _ (pb, Aw, 65536) HP (or_introl eq_refl)) as (BR1 & _ & _ & BR2 & _). cbn [blk_addr blk_size fst snd] in BR1, BR2.
      assert (EUa : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
      pose proof ZS as ZS0. pose proof GA as GA0. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. unfold dsA_raw in GA.
      unfold implM. iprefix.
      zstep. zstep. if_false. zstep. zstep. zstep.
      apply evt_done.
      replace (ret_pc (wz Z_ZCFREE)) with (wz Z_ZCFREE) by (symmetry; unfold Z_ZCFREE; rpc).
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm sk POST msx) end.
      eapply (dend_zfree FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ sk _ pb Aw 65536 lo B errv);
        [ exact HP | left; reflexivity | exact AUX | rewrite E32; exact SPB | rewrite E32; exact STK | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERRC | exact MI
        | reflexivity | reflexivity | ].
      intros s1' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1 MIa STa ERRa AUXa HPRa EFAa ESOa HPa.
      rewrite (lb_remove_head pb _ _ _ (HND _ _ _ HP)) in HPRa, HPa. rewrite E32 in HPRa, STa.
      assert (ENVa : lx_env m1 s1' (([]) ++ [(bs, As, 5968)]) LB SP32 tp B lo errv canary).
      { eapply (lx_env_heap mk m1 sk s1'); [exact ENV| rewrite E32; eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; first [apply in_or_app; right; exact Hb | right; exact Hb]]| exact HPa| exact MIa
          | rewrite E32; exact STa| exact ERRa| exact AUXa]. }
      assert (PRa : lx_pres LB (bv_unsigned sp) X m m1).
      { eapply lx_pres_trans; [exact PR|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; first [apply in_or_app; right; exact Hb | right; exact Hb]]. }
      tr_st HPRa GA GAa (bs, As, 5968). tr_up HPRa ZS ZSa. tr_up HPRa FR FRa.
      clear GA ZS.
      replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0x110)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0x110)%Z)) by (symmetry; rpc).
      pose proof (munch_refl [] m1) as MUa. pose proof (wmono_refl usegs m1) as WMa.
      unfold implM. iprefix.
      zstep. zstep. zstep.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s1' POST msx) end.
      eapply (dk_site5 ob oh op (Some pb)); [| exact B63].
      split; [exact ENVa|]. split; [exact PRa|]. split; [rewrite ESOa; exact ESO|]. split; [rewrite EFAa; exact EFA|].
      split; [unfold zs_raw, zs_pub; cbn [app]; exact ZSa|]. split; [unfold dsA_raw; exact GAa| exact FRa].
    -
      cbn [oadr oblk app] in ENV, GA.
      unfold zs_raw, zs_pub in ZS. cbn [app] in ZS.
      pose proof GA as GA0. unfold dsA_raw in GA.
      unfold implM. iprefix.
      zstep. zstep. if_true. zstep. zstep.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm sk POST msx) end.
      cbn [bind lops Target.ops lib_free lib_free_opt]. apply implM_ret_bind.
      eapply (dk_site5 ob oh op None); [| exact B63].
      split; [exact ENV|]. split; [exact PR|]. split; [exact ESO|]. split; [exact EFA|]. split; [exact ZS|]. split; [exact GA0| exact FR].
  Qed.

  Lemma dk_site3 : forall (ob oh op ow : option bptr) (sk : PState) (mk : mem) (ra' a1' a3' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    DK ob oh op ow (oblk op Ap 65536 ++ oblk ow Aw 65536) sk mk -> B < 2^63 ->
    implM usegs (lib_free lops op ;;- lib_free lops ow ;;- lib_free lops (Some bs) ;;- K) sk POST
      (MS (mkR ra' SP32 gp tp t0' t1' t2' (wz 666) (wz S) (wz S) a1' (wz As) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0xd4)%Z)) fc None mk (seg_rom usegs)).
  Proof.
    intros ob oh op ow sk mk ra' a1' a3' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' (ENV & PR & ESO & EFA & ZS & GA & FR) B63.
    pose proof ENV as (HP & _ & _ & _ & _ & AUX & SPB & _ & STK & _ & _ & ERRC & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold Z_DEFLATEEND_STACK, RFREE_STACK in LOSP. unfold strm_in_frame, ZS_SIZEOF in SIF.
    assert (E32 : bv_unsigned SP32 = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    rewrite E32 in STK, SPB. unfold errno_addr in ERRC.
    pose proof (munch_refl [] mk) as MU. pose proof (wmono_refl usegs mk) as WM.
    destruct op as [pb|].
    -
      cbn [oadr oblk app] in HP, ENV, GA.
      pose proof (HBR _ _ _ (pb, Ap, 65536) HP (or_introl eq_refl)) as (BR1 & _ & _ & BR2 & _). cbn [blk_addr blk_size fst snd] in BR1, BR2.
      assert (EUa : bv_unsigned (wz Ap) = Ap) by (apply unsigned_lit; lia).
      pose proof ZS as ZS0. pose proof GA as GA0. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. unfold dsA_raw in GA.
      unfold implM. iprefix.
      zstep. zstep. if_false. zstep. zstep. zstep.
      apply evt_done.
      replace (ret_pc (wz Z_ZCFREE)) with (wz Z_ZCFREE) by (symmetry; unfold Z_ZCFREE; rpc).
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm sk POST msx) end.
      eapply (dend_zfree FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ sk _ pb Ap 65536 lo B errv);
        [ exact HP | left; reflexivity | exact AUX | rewrite E32; exact SPB | rewrite E32; exact STK | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERRC | exact MI
        | reflexivity | reflexivity | ].
      intros s1' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1 MIa STa ERRa AUXa HPRa EFAa ESOa HPa.
      rewrite (lb_remove_head pb _ _ _ (HND _ _ _ HP)) in HPRa, HPa. rewrite E32 in HPRa, STa.
      assert (ENVa : lx_env m1 s1' ((oblk ow Aw 65536) ++ [(bs, As, 5968)]) LB SP32 tp B lo errv canary).
      { eapply (lx_env_heap mk m1 sk s1'); [exact ENV| rewrite E32; eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; first [apply in_or_app; right; exact Hb | right; exact Hb]]| exact HPa| exact MIa
          | rewrite E32; exact STa| exact ERRa| exact AUXa]. }
      assert (PRa : lx_pres LB (bv_unsigned sp) X m m1).
      { eapply lx_pres_trans; [exact PR|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; first [apply in_or_app; right; exact Hb | right; exact Hb]]. }
      tr_st HPRa GA GAa (bs, As, 5968). tr_up HPRa ZS ZSa. tr_up HPRa FR FRa.
      clear GA ZS.
      replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0xe8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0xe8)%Z)) by (symmetry; rpc).
      pose proof (munch_refl [] m1) as MUa. pose proof (wmono_refl usegs m1) as WMa.
      unfold implM. iprefix.
      zstep. zstep. zstep. if_false. zstep. zstep.
      replace (negb (bv_eqb (wz (Z.land As 7)) (wz 0))) with false; [cbv_concl_iota| symmetry; rewrite (land7_of_mod8' As) by (Z.div_mod_to_equations; lia); reflexivity].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s1' POST msx) end.
      eapply (dk_site4 ob oh (Some pb) ow); [| exact B63].
      split; [exact ENVa|]. split; [exact PRa|]. split; [rewrite ESOa; exact ESO|]. split; [rewrite EFAa; exact EFA|].
      split; [unfold zs_raw, zs_pub; cbn [app]; exact ZSa|]. split; [unfold dsA_raw; exact GAa| exact FRa].
    -
      cbn [oadr oblk app] in ENV, GA.
      pose proof GA as GA0. unfold dsA_raw in GA.
      unfold implM. iprefix.
      zstep. zstep. if_true. zstep. if_false. zstep. zstep. replace (negb (bv_eqb (wz (Z.land As 7)) (wz 0))) with false; [cbv_concl_iota| symmetry; rewrite (land7_of_mod8' As) by (Z.div_mod_to_equations; lia); reflexivity].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm sk POST msx) end.
      cbn [bind lops Target.ops lib_free lib_free_opt]. apply implM_ret_bind.
      eapply (dk_site4 ob oh None ow); [| exact B63].
      split; [exact ENV|]. split; [exact PR|]. split; [exact ESO|]. split; [exact EFA|]. split; [exact ZS|]. split; [exact GA0| exact FR].
  Qed.

  Lemma dk_site2 : forall (ob oh op ow : option bptr) (sk : PState) (mk : mem) (ra' a1' a3' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    DK ob oh op ow (oblk oh Ah 65536 ++ oblk op Ap 65536 ++ oblk ow Aw 65536) sk mk -> B < 2^63 ->
    implM usegs (lib_free lops oh ;;- lib_free lops op ;;- lib_free lops ow ;;- lib_free lops (Some bs) ;;- K) sk POST
      (MS (mkR ra' SP32 gp tp t0' t1' t2' (wz 666) (wz S) (wz S) a1' (wz As) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0xac)%Z)) fc None mk (seg_rom usegs)).
  Proof.
    intros ob oh op ow sk mk ra' a1' a3' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' (ENV & PR & ESO & EFA & ZS & GA & FR) B63.
    pose proof ENV as (HP & _ & _ & _ & _ & AUX & SPB & _ & STK & _ & _ & ERRC & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold Z_DEFLATEEND_STACK, RFREE_STACK in LOSP. unfold strm_in_frame, ZS_SIZEOF in SIF.
    assert (E32 : bv_unsigned SP32 = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    rewrite E32 in STK, SPB. unfold errno_addr in ERRC.
    pose proof (munch_refl [] mk) as MU. pose proof (wmono_refl usegs mk) as WM.
    destruct oh as [pb|].
    -
      cbn [oadr oblk app] in HP, ENV, GA.
      pose proof (HBR _ _ _ (pb, Ah, 65536) HP (or_introl eq_refl)) as (BR1 & _ & _ & BR2 & _). cbn [blk_addr blk_size fst snd] in BR1, BR2.
      assert (EUa : bv_unsigned (wz Ah) = Ah) by (apply unsigned_lit; lia).
      pose proof ZS as ZS0. pose proof GA as GA0. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. unfold dsA_raw in GA.
      unfold implM. iprefix.
      zstep. zstep. if_false. zstep. zstep. zstep.
      apply evt_done.
      replace (ret_pc (wz Z_ZCFREE)) with (wz Z_ZCFREE) by (symmetry; unfold Z_ZCFREE; rpc).
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm sk POST msx) end.
      eapply (dend_zfree FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ sk _ pb Ah 65536 lo B errv);
        [ exact HP | left; reflexivity | exact AUX | rewrite E32; exact SPB | rewrite E32; exact STK | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERRC | exact MI
        | reflexivity | reflexivity | ].
      intros s1' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1 MIa STa ERRa AUXa HPRa EFAa ESOa HPa.
      rewrite (lb_remove_head pb _ _ _ (HND _ _ _ HP)) in HPRa, HPa. rewrite E32 in HPRa, STa.
      assert (ENVa : lx_env m1 s1' ((oblk op Ap 65536 ++ oblk ow Aw 65536) ++ [(bs, As, 5968)]) LB SP32 tp B lo errv canary).
      { eapply (lx_env_heap mk m1 sk s1'); [exact ENV| rewrite E32; eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; first [apply in_or_app; right; exact Hb | right; exact Hb]]| exact HPa| exact MIa
          | rewrite E32; exact STa| exact ERRa| exact AUXa]. }
      assert (PRa : lx_pres LB (bv_unsigned sp) X m m1).
      { eapply lx_pres_trans; [exact PR|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; first [apply in_or_app; right; exact Hb | right; exact Hb]]. }
      tr_st HPRa GA GAa (bs, As, 5968). tr_up HPRa ZS ZSa. tr_up HPRa FR FRa.
      clear GA ZS.
      replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0xc0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0xc0)%Z)) by (symmetry; rpc).
      pose proof (munch_refl [] m1) as MUa. pose proof (wmono_refl usegs m1) as WMa.
      unfold implM. iprefix.
      zstep. zstep. zstep. if_false. zstep. zstep.
      replace (negb (bv_eqb (wz (Z.land As 7)) (wz 0))) with false; [cbv_concl_iota| symmetry; rewrite (land7_of_mod8' As) by (Z.div_mod_to_equations; lia); reflexivity].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s1' POST msx) end.
      eapply (dk_site3 ob (Some pb) op ow); [| exact B63].
      split; [exact ENVa|]. split; [exact PRa|]. split; [rewrite ESOa; exact ESO|]. split; [rewrite EFAa; exact EFA|].
      split; [unfold zs_raw, zs_pub; cbn [app]; exact ZSa|]. split; [unfold dsA_raw; exact GAa| exact FRa].
    -
      cbn [oadr oblk app] in ENV, GA.
      pose proof GA as GA0. unfold dsA_raw in GA.
      unfold implM. iprefix.
      zstep. zstep. if_true. zstep. if_false. zstep. zstep. replace (negb (bv_eqb (wz (Z.land As 7)) (wz 0))) with false; [cbv_concl_iota| symmetry; rewrite (land7_of_mod8' As) by (Z.div_mod_to_equations; lia); reflexivity].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm sk POST msx) end.
      cbn [bind lops Target.ops lib_free lib_free_opt]. apply implM_ret_bind.
      eapply (dk_site3 ob None op ow); [| exact B63].
      split; [exact ENV|]. split; [exact PR|]. split; [exact ESO|]. split; [exact EFA|]. split; [exact ZS|]. split; [exact GA0| exact FR].
  Qed.
  End Walk.

  Local Notation "x ;;- k" := (bind lops x (fun _ => k)) (at level 62, right associativity).

  Theorem deflateEnd_rawK : forall {A : Type} (K : M PState A) (POST : A -> PState -> machine_state -> Prop)
         (S As Ab Ah Ap Aw : Z) (bs : bptr) (sx : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word)
         (pPO pGZ : word) (h1 h2 h3 h4 h5 : list byte) (ob oh op ow : option bptr)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : PState) (LB : list block) (lo B : Z) (errv canary : word),
    lx_env m s ((oblk ob Ab 65536 ++ oblk oh Ah 65536 ++ oblk op Ap 65536 ++ oblk ow Aw 65536) ++ [(bs, As, 5968)]) LB sp tp B lo errv canary ->
    rw_cells usegs m S (zs_raw As ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    rw_cells usegs m As (dsA_raw (wz S) (wz (oadr ob Ab)) pPO pGZ (wz (oadr ow Aw)) (wz (oadr op Ap)) (wz (oadr oh Ah)) sx h1 h2 h3 h4 h5) ->
    ds_status sx = 666 ->
    strm_in_frame sp S B -> lo <= bv_unsigned sp - Z_DEFLATEEND_STACK ->
    a0 = wz S ->
    (forall (s' : PState) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       lx_env m' s' [] LB sp tp B lo errv canary ->
       lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m' -> ps_so s' = ps_so s -> ps_fa s' = ps_fa s ->
       rw_cells usegs m' S (zs_raw 0 ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
       implM usegs K s' POST
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom usegs))) ->
    implM usegs (lib_free lops ob ;;- lib_free lops oh ;;- lib_free lops op ;;- lib_free lops ow ;;- lib_free lops (Some bs) ;;- K) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATEEND_A) fc None m (seg_rom usegs)).
Proof.
    intros until canary. intros ENV ZS GA ST666 SIF LOSP -> KONT.
    pose proof ENV as (HP & _ & _ & _ & _ & AUX & SPB & B63 & STK & CEIL & GLO & ERRC & TP & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (RAS : 0 < As /\ As + 5968 <= lo).
    { pose proof (HBR _ _ _ (bs, As, 5968) HP ltac:(apply in_or_app; left; apply in_or_app; right; left; reflexivity)) as (X1 & _ & _ & X2 & _).
      cbn [blk_addr blk_size fst snd] in X1, X2. lia. }
    subst tp. unfold errno_addr in ERRC.
    pose proof (HBR _ _ _ (bs, As, 5968) HP ltac:(apply in_or_app; left; apply in_or_app; right; left; reflexivity)) as (_ & ALAS & _ & _ & _).
    assert (ALAS8 : As mod 8 = 0) by (pose proof (Z.div_mod As 16 ltac:(discriminate)) as DM; rewrite ALAS in DM; rewrite Z.add_0_r in DM; rewrite DM; replace (16 * (As / 16)) with ((2 * (As / 16)) * 8) by ring; apply Z.mod_mul; discriminate).
    pose proof LOSP as LOSP'. unfold Z_DEFLATEEND_STACK, RFREE_STACK in LOSP'. pose proof SIF as SIF'. unfold strm_in_frame, ZS_SIZEOF in SIF'.
    pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (SNZ : 0 < S) by (pose proof alloc_ceiling_range as CR; lia).
    destruct SIF' as (SA0 & _ & S8).
    unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. unfold dsA_raw in GA.
    unfold implM. iprefix. unfold Z_DEFLATEEND_A.
    zstep. carve_frame 32%nat STK.
    zstep. zstep. zstep.
    repeat (match goal with H : rw_cells usegs m ?A ?cs |- _ => let T := fresh "ZT" in pose proof (rw_cells_munch_out _ _ _ _ _ H MU ltac:(unfold disjoint_from; cbn; lia)) as T end). zh_gc.
    zstep. zstep. if_false.
    zstep. zstep. replace (negb (bv_eqb (wz (Z.land (Z.land S 18446744073709551615) 7)) (wz 0))) with false; [cbv_concl_iota| symmetry; rewrite <- (Z.land_assoc S 18446744073709551615 7); replace (Z.land 18446744073709551615 7) with 7 by reflexivity; rewrite (land7_of_mod8' S) by (Z.div_mod_to_equations; lia); reflexivity].
    zstep. zstep. if_false.
    zstep. zstep. if_false.
    zstep. zstep. if_false.
    zstep. zstep. replace (negb (bv_eqb (wz (Z.land As 7)) (wz 0))) with false; [cbv_concl_iota| symmetry; rewrite (land7_of_mod8' As) by (exact ALAS8); reflexivity].
    zstep. zstep. if_true. zstep. zstep. zstep. zstep.
    rewrite ST666, (sx32_wz 666) by lia. if_true.
    zstep. zstep. if_false. zstep. zstep. if_false. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ENV1 : lx_env mm s ((oblk ob Ab 65536 ++ oblk oh Ah 65536 ++ oblk op Ap 65536 ++ oblk ow Aw 65536) ++ [(bs, As, 5968)]) LB
                       (wz (bv_unsigned sp + -32)) (MallocRep.wz RATP) B lo errv canary) end.
    { eapply (lx_env_munch [(lo, bv_unsigned sp)] m _); [exact HFRAME| exact ENV| exact MU| exact WM| assumption| rewrite E32; exact STK| rewrite E32; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. unfold GLOBALS_TOP in GLO. split; [lia| exact I]. }
    assert (LBR : forall bx, In bx LB -> blk_addr bx + blk_size bx <= lo).
    { intros bx Hb. pose proof (HBR _ _ _ bx HP (in_or_app _ _ bx (or_intror Hb))) as (_ & _ & _ & X1 & _). lia. }
    assert (PR0 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m0).
    { eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [outside fst snd]; (split; [|exact I]).
      - lia.
      - specialize (LBR bx Hb). lia.
      - unfold GLOBALS_TOP in GLO. lia. }

    pose proof ENV1 as (HP1 & _ & _ & _ & _ & AUX1 & SPB1 & _ & STK1 & _ & _ & ERR1 & _ & MI1). rewrite E32 in STK1, SPB1. unfold errno_addr in ERR1.
    destruct ob as [pb|].
    - cbn [oadr oblk app] in HP1, ENV1, GA.
      pose proof (HBR _ _ _ (pb, Ab, 65536) HP1 (or_introl eq_refl)) as (BR1 & _ & _ & BR2 & _). cbn [blk_addr blk_size fst snd] in BR1, BR2.
      assert (EUa : bv_unsigned (wz Ab) = Ab) by (apply unsigned_lit; lia).
      zstep. zstep. zstep. if_false. zstep. zstep.
      apply evt_done.
      replace (ret_pc (wz Z_ZCFREE)) with (wz Z_ZCFREE) by (symmetry; unfold Z_ZCFREE; rpc).
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s POST msx) end.
      eapply (dend_zfree FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ s _ pb Ab 65536 lo B errv);
        [ exact HP1 | left; reflexivity | exact AUX1 | rewrite E32; exact SPB1 | rewrite E32; exact STK1 | exact CEIL | rewrite E32; unfold RFREE_STACK; lia | exact ERR1 | exact MI1
        | reflexivity | reflexivity | ].
      intros s1' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1 MIa STa ERRa AUXa HPRa EFAa ESOa HPa.
      rewrite (lb_remove_head pb _ _ _ (HND _ _ _ HP1)) in HPRa, HPa. rewrite E32 in HPRa, STa.
      assert (ENVa : lx_env m1 s1' ((oblk oh Ah 65536 ++ oblk op Ap 65536 ++ oblk ow Aw 65536) ++ [(bs, As, 5968)]) LB (wz (bv_unsigned sp + -32)) (MallocRep.wz RATP) B lo errv canary).
      { eapply (lx_env_heap m0 m1 s s1'); [exact ENV1| rewrite E32; eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; apply in_or_app; right; exact Hb]| exact HPa| exact MIa
          | rewrite E32; exact STa| exact ERRa| exact AUXa]. }
      assert (PRa : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m1).
      { eapply lx_pres_trans; [exact PR0|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPRa| lia| intros bx Hb; apply in_or_app; right; exact Hb]. }
      assert (AGZ : agree_on S (S + ZS_SIZEOF) m0 m1).
      { pose proof SIF as SIFx. unfold strm_in_frame, ZS_SIZEOF in SIFx. destruct SIFx as (SA0x & SBx & _). unfold ZS_SIZEOF in *.
        eapply (agree_on_hpres _ _ _ _ _ _ HPRa); [lia | lia | intros ?a ?Ha; cbn in Ha; unfold rclient_addr; apply or_introl; lia]. }
      pose proof (U.Z_dview.rw_cells_agree _ _ _ _ ZS AGZ) as ZSa.
      assert (AGF : agree_on (bv_unsigned sp + -32) (bv_unsigned sp + -32 + 32) m0 m1).
      { eapply (agree_on_hpres _ _ _ _ _ _ HPRa); [lia | lia | intros ?a ?Ha; cbn in Ha; unfold rclient_addr; apply or_introl; lia]. }
      pose proof (U.Z_dview.rw_cells_agree _ _ _ _ FR AGF) as FRa.
      tr_st HPRa GA GAa (bs, As, 5968).
      clear GA ZS.
      replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0x98)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateEnd + 0x98)%Z)) by (symmetry; rpc).
      pose proof (munch_refl [] m1) as MUa. pose proof (wmono_refl usegs m1) as WMa.
      unfold implM. iprefix.
      zstep. zstep. zstep. if_false. zstep. zstep.
      replace (negb (bv_eqb (wz (Z.land As 7)) (wz 0))) with false; [cbv_concl_iota| symmetry; rewrite (land7_of_mod8' As) by (Z.div_mod_to_equations; lia); reflexivity].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s1' POST msx) end.
      eapply (dk_site2 K POST S As Ab Ah Ap Aw bs sx ni ai ti no ao to p1 p2 msg opq dt p3 adl resv pPO pGZ h1 h2 h3 h4 h5)
        with (B := B) (lo := lo) (LB := LB) (m := m) (s := s) (errv := errv) (canary := canary) (junk := junk) (ra := ra) (s0 := s0) (s1 := s1) (ob := Some pb);
        [ exact SIF | exact LOSP | exact CEIL | exact GLO | exact RAS | exact ALAS | exact KONT | | exact B63 ].
      split; [exact ENVa|]. split; [exact PRa|]. split; [exact ESOa|]. split; [exact EFAa|].
      split; [unfold zs_raw, zs_pub; cbn [app]; exact ZSa|]. split; [unfold dsA_raw; exact GAa| exact FRa].
    - cbn [oadr oblk app] in ENV1, GA.
      zstep. zstep. zstep. if_true. zstep. if_false. zstep. zstep. replace (negb (bv_eqb (wz (Z.land As 7)) (wz 0))) with false; [cbv_concl_iota| symmetry; rewrite (land7_of_mod8' As) by (Z.div_mod_to_equations; lia); reflexivity].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s POST msx) end.
      cbn [bind lops Target.ops lib_free lib_free_opt]. apply implM_ret_bind.
      eapply (dk_site2 K POST S As Ab Ah Ap Aw bs sx ni ai ti no ao to p1 p2 msg opq dt p3 adl resv pPO pGZ h1 h2 h3 h4 h5)
        with (B := B) (lo := lo) (LB := LB) (m := m) (s := s) (errv := errv) (canary := canary) (junk := junk) (ra := ra) (s0 := s0) (s1 := s1) (ob := None);
        [ exact SIF | exact LOSP | exact CEIL | exact GLO | exact RAS | exact ALAS | exact KONT | | exact B63 ].
      split; [exact ENV1|]. split; [exact PR0|]. split; [reflexivity|]. split; [reflexivity|].
      split; [unfold zs_raw, zs_pub; cbn [app]; exact ZS|]. split; [unfold dsA_raw; exact GA| exact FR].
Qed.
End DENDK.
End WithCeiling0.
