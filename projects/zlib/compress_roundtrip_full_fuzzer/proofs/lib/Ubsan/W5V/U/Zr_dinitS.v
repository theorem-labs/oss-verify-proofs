(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                     the UBSan 1.4 draft (DEV) of this deflateInit2_ walk, made by                           from           's d7 stage copy
   (below): frame 80 (+ sd s7), the 1.4 pcs (trap        ; zalloc returns         /         /         /         /        ),
   state 5968, memset(s, 0, 5968) before the recasts (HZz), the window step at mz. Unbuilt. *)
(** * W5V.U.Zr_dinitS - the U twin (UBSan round-trip image RtImageU) of plain live                   (md5 of record in the unit table),
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(* unit-d            W5 §1 / Z2: generated from Zr_dinit.v md5                                  by                          dinit: the entry register a5 = st, the post and the tail at [st] *)
(* unit-d           , W5 §1 (         ): deflateInit2_ at         on a harness stream, as run_init's caller calls it
   (level lv in 0..9, method 8, windowBits 15, memLevel 8, strategy st in 0..4): the stream's zalloc / zfree are rt_zalloc /
   rt_zfree (W5R's Z_ZCALLOC / Z_ZCFREE), so deflateInit2_ keeps them and every ZALLOC reaches rt_zalloc
   (Zs_rtz.rtz_alloc). The machine implements M1's allocation program [dalloc_s' 15 8] (RtMSpec's dalloc_s, verbatim
   in Zr_m1), and its post is W5's deflateInit post at the five blocks' addresses (Zr_dinit_tailS.deflateInit_postGAS).

   The walk is W5P's Zg_dinitG (deflateInit_ at        , zcalloc) re-cut: it starts after deflateInit_'s six register
   moves, takes the zalloc != 0 / zfree != 0 branches, and calls rt_zalloc five times; rt_zalloc aborts on NULL, so the
   Z_MEM_ERROR branch is the Unr leaf of M1's program and is not walked. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_lib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_pieces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dreset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dendk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_dinit_pieces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dinit_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_cfgtab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dinit_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dmodelS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinit_tailS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_m1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b
  ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst ubsan_halts.Z.DeflateTaintRel ubsan_halts.Z.ZTaint
  ubsan_halts.Z.BoundPat ubsan_halts.Z.ZPat ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Notation MP := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState).

Definition Z_DEFLATEINIT2_ : Z := (symaddr Symbols.Ubsan.s_deflateInit2_).
Definition Z_DEFLATEINIT2_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x34c)%Z).

(*                    (       's cure,               Zg_dinitG_dflt l.85-91): tr_up / tr_blk again, naming
   W5U.U.Z_dview in full: the pieces' copies name `Z_dview.rw_cells_agree`, which resolves to a plain-image Z_dview in
   this file's import context. *)
Ltac tr_up HPR H Hn :=
  pose proof (W5U.U.Z_dview.rw_cells_agree _ _ _ _ H ltac:(eapply (agree_on_hpres _ _ _ _ _ _ HPR); [lia| cbn; lia| intros ?a ?Ha; cbn in Ha; left; lia])) as Hn.
Ltac tr_blk HPR H Hn blk IN :=
  pose proof (W5U.U.Z_dview.rw_cells_agree _ _ _ _ H ltac:(eapply (agree_on_hpres _ _ _ _ _ _ HPR); [lia| cbn; lia
    | intros ?a ?Ha; cbn in Ha; right; right; exists blk; split; [exact IN| cbn; lia]])) as Hn.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** the post at M1's answer: W5's deflateInit post at the five blocks M1's program names *)
Definition dinitRS_post (lv st : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (b : dblk') (s' : PState) : machine_state -> Prop :=
  let '((ps, As), (pw, Aw), (pp, Ap), (ph, Ah), (pb, Ab)) := b in
  deflateInit_postGAS lv st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m
    As Aw Ap Ah Ab (Some (ps, pw, pp, ph, pb)) s'.

(** deflateInit2_(strm, lva, 8, 15, 8, st, version, 112) on a stream run_init set up, stated at level [lvp] and strategy [st] *)
Definition deflateInit2_stmtRS (lva lvp st : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint lva -> a2 = wz 8 -> a3 = wz 15 -> a4 = wz 8 -> a5 = wz st -> a6 = wz A_ZVERSION -> a7 = wz ZS_SIZEOF ->
  implM usegs (dalloc_s' 15 8) s
        (dinitRS_post lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT2_) fc None m (seg_rom usegs)).

Lemma implM_ret_inv : forall {A} (a : A) (s : PState) (Q : A -> PState -> machine_state -> Prop) ms,
  implM usegs (mret a) s Q ms -> evt usegs (Q a s) ms.
Proof. intros A a s Q ms H. exact H. Qed.

Section DINITR.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HTRI : tr_init_stmt.
  Local Notation rtz_allocH := (rtz_alloc MALLOC HBR HFRAME).
  Local Notation dinit_env_munchH := (dinit_env_munch HBR HFRAME).
  Local Notation dinit_pres_munchH := (dinit_pres_munch HND HBR HBD).
  Local Notation dinit_env_munchZH := (dinit_env_munchZ HBR HFRAME).
  Local Notation dinit_pres_munchZH := (dinit_pres_munchZ HND HBR HBD).
  Local Notation buf_inH := (buf_in HBR).
  Local Notation buf_disjH := (buf_disj HND HBR HBD).

  Theorem deflateInit2_proofRS : forall lv st : Z, 0 <= lv <= 9 -> 0 <= st <= 4 -> deflateInit2_stmtRS lv lv st.
  Proof using All.
    intros lv st Hlv Hst. unfold deflateInit2_stmtRS. intros until canary. intros ENV ZS SIF LOSP SP16 FRM -> -> -> -> -> -> -> ->.
    pose proof ENV as (HP & _ & ZLS & _ & _ & AUX & SPB & B63 & STK & CEIL & GLO & ERRC & TP & MI). cbn [app] in HP.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    subst tp. unfold errno_addr in ERRC.
    unfold Z_DEFLATEINIT_STACK, RMALLOC_STACK in LOSP. unfold strm_in_frame, ZS_SIZEOF in SIF.
    assert (LBR : forall bx, In bx LB -> blk_addr bx + blk_size bx <= lo).
    { intros bx Hb. pose proof (HBR _ _ _ bx HP Hb) as (_ & _ & _ & X1 & _). lia. }
    pose proof GLO as GLO'. unfold GLOBALS_TOP in GLO'.
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (E64 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
    unfold zs_pub in ZS. cbn [app] in ZS.
    destruct (zs_tail_recast m S [C8 (Zlib_iface.wz ni); C4 (Zlib_iface.wz ai); CB 4 p1; C8 (Zlib_iface.wz ti); C8 (Zlib_iface.wz no); C4 (Zlib_iface.wz ao); CB 4 p2;
                                  C8 (Zlib_iface.wz to); C8 jmsg; C8 jstate; C8 (Zlib_iface.wz Z_ZCALLOC); C8 (Zlib_iface.wz Z_ZCFREE); C8 (Zlib_iface.wz 0)] jrest ZS) as (dt0 & p30 & adl0 & resv0 & ZS').
    clear ZS. rename ZS' into ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
    pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    unfold dalloc_s'. rewrite dsizes'_15_8. cbv beta iota zeta.
    unfold implM. iprefix. unfold Z_DEFLATEINIT2_, A_ZVERSION, ZS_SIZEOF, wint, MallocRep.wz in *.
    replace (lv mod 2 ^ 64) with lv by (symmetry; apply Z.mod_small; lia).
    assert (EUlv : bv_unsigned (wz lv) = lv) by (apply unsigned_lit; lia).
    assert (EUst : bv_unsigned (wz st) = st) by (apply unsigned_lit; lia).
    assert (ESst : bv_signed (wz st) = st)
      by (rewrite Z_to_bv_signed; apply bv_swrap_small; unfold bv_half_modulus, bv_modulus;
          change (2 ^ Z.of_N 64 / 2) with (2 ^ 63); lia).

    carve_frame 80%nat STK.
    do 10 zstep. (* 1.4: + sd s7,8(sp) *)
    zstep. zstep. zstep. if_false.
    zstep. zstep. if_false.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      let bs := eval vm_compute in (option.default [] (image_bytes usegs (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x125)%Z) 1)) in
      assert (VER : ro_cells usegs mm (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x125)%Z) [CB (length bs) bs])
        by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
    cbn [length] in VER.
    zstep. zstep. zstep. if_false.
    zstep. zstep. if_false.
    ustep Z_DEFLATEINIT2_TRAP.
    ustep Z_DEFLATEINIT2_TRAP.
    zs. zs. zs. if_false.
    zs. zs. if_false.
    zs. zs. if_false.
    zs. if_false.
    zs. zs. if_true.
    zs. zs. zs. zs. if_false.
    zs. zs. if_false.
    zs. zs. if_false.
    zs. zs. zs. if_false.
    zs. zs. zs. if_false.
    zs. zs. zs. zs. if_false.
    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. zs. zs. zs. (* 1.4: + mv a2,s2 (       ) *)
    clear VER.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mR0 end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ENV0 : lx_env mm s [] LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv canary) end.
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m _); [exact HFRAME| exact ENV| exact MU| exact WM| eassumption| rewrite E64; exact STK| rewrite E64; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor; [left; cbn [fst]; lia| constructor]].
      - intros a Ha. cbn [outside fst snd]. split; [lia| split; [lia| exact I]]. }
    assert (PR0 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mR0).
    { eapply lx_pres_of_munch; [exact MU| exact WM|].
      intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; cbn [outside fst snd]; (split; [|split; [|exact I]]); try lia.
      specialize (LBR bx Hb). lia. }
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm s (dinitRS_post lv st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.

    (* the state: rt_zalloc(opaque, 1, 5968) *)
    eapply (rtz_allocH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mR0 s [] LB 1 5968 lo B errv canary);
      [ exact ENV0 | rewrite E64; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros ps As jks st1 m1 errv1 u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 ENV1 HPR1 EFA1 ESO1 BRs CBs.
    change (rtz_n 1 5968) with 5968 in ENV1, BRs, CBs.
    rewrite E64 in HPR1. cbn [app] in HPR1.
    pose proof ENV1 as (_ & _ & _ & _ & _ & AUX1 & _ & _ & ST1 & _ & _ & ERR1 & _ & MI1). rewrite E64 in ST1. unfold errno_addr in ERR1.
    cbv beta.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x16c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x16c)%Z)) by (symmetry; rpc).
    assert (PR1 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m1).
    { eapply lx_pres_trans; [exact PR0|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR1| lia| intros bx Hb; exact Hb]. }
    pose proof (Drv_kit.rw_cells_agree _ _ _ _ _ (agree_of_lx_pres _ _ _ _ _ (lx_pres_of_heap_pres _ _ [] _ _ HPR1)) ZS
                  ltac:(intros a Ha; cbn in Ha; apply stack_client; [lia| cbn [rin_ivs]; tauto])) as ZS1.
    pose proof (Drv_kit.rw_cells_agree _ _ _ _ _ (agree_of_lx_pres _ _ _ _ _ (lx_pres_of_heap_pres _ _ [] _ _ HPR1)) FR
                  ltac:(intros a Ha; cbn in Ha; apply stack_client; [lia| cbn [rin_ivs]; tauto])) as FR1.
    clear ZS FR.
    pose proof (box _ CBs) as CBX. pose proof (box _ BRs) as BRX.
    destruct BRs as (BRs1 & BRs2 & _ & BRs3 & BRs4).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).

    (*         1.4 (UBSan         ..): mv s1,a0; li a0,-4; beqz s1; then memset(s, 0, 5968) of the WHOLE block
       (mv a0,s1; li a1,0; mv a2,s2;            ) before any store into the state (plain 1.4 memsets s + 8 only) *)
    unfold implM. iprefix.
    zs. zs. zs. if_false.
    zs. zs. zs. zs.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := As) (C := 0) (N := 5968); [exact CBs| eassumption| lia| lia| lia| lia] |] end.
    intros msz POSTZ. unfold memset_postZ in POSTZ. destruct_exs POSTZ.
    destruct POSTZ as (Ez & MUz & WMz & MIz & CBzr). subst msz.
    lazymatch type of MUz with munch _ _ ?mm => rename mm into mz end.
    transport_after_call usegs m1 mz MUz WMz.
    try (replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x188)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x188)%Z)) by (symmetry; rpc)).
    change (0 mod 256) with 0 in CBzr.
    set (jkz := repeat (Z_to_bv 8 0) (Z.to_nat 5968)) in CBzr.
    assert (HZz : forall k, 8 <= Z.of_nat k < 5968 -> nth k jkz (Z_to_bv 8 0) = Z_to_bv 8 0)
      by (intros k Hk; unfold jkz; apply nth_repeat).
    rename CBzr into CBz.
    pose proof (box _ CBz) as CBXz.
    assert (MUz' : munch (WZ As) m1 mz) by (unfold WZ; exact MUz).
    assert (ENV1z : lx_env mz st1 [(ps, As, 5968)] LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv1 canary)
      by (eapply (dinit_env_munchZH m1 mz); [exact ENV1| exact MUz'| exact WMz| exact MIz| left; reflexivity| lia| lia]).
    assert (PR1z : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mz).
    { destruct ENV1 as (HPx & _).
      eapply (dinit_pres_munchZH LB _ m m1 mz st1 [(ps, As, 5968)]); [exact PR1| exact MUz'| exact WMz| exact HPx| left; reflexivity| lia]. }
    clear MUz MUz' WMz.
    pose proof (recast_A mz As jkz 0%N dinit_cs CBz) as GA.
    pose proof (recast_D mz As jkz 0%N dinit_cs CBz HZz) as GD.
    pose proof (box _ (recast_Bi mz As jkz 0%N dinit_cs CBz)) as RBi. pose proof (box _ (recast_C mz As jkz 0%N dinit_cs CBz)) as RC.
    pose proof (recast_lt mz As jkz 0%N dinit_cs CBz) as Rlt. pose proof (recast_dt mz As jkz 0%N dinit_cs CBz) as Rdt.
    pose proof (recast_bt mz As jkz 0%N dinit_cs CBz) as Rbt. pose proof (recast_blc mz As jkz 0%N dinit_cs CBz) as Rblc.
    pose proof (recast_heap mz As jkz 0%N dinit_cs CBz) as Rheap. pose proof (recast_dep mz As jkz 0%N dinit_cs CBz) as Rdep.
    clear CBz.
    unfold dsA_raw in GA. unfold dsD_raw in GD.
    cbn [ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match
         ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water] in GA, GD.
    pose proof (agree_on_refl (As + 212) (As + 5881) mz) as AGs.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mz) as MU1. pose proof (wmono_refl usegs mz) as WM1.
    (* 1.4: mv s1,a0 / li a0,-4 / beqz s1 ran before the memset; next                                             *)
    zs. zs. ustep Z_DEFLATEINIT2_TRAP.
    do 30 zs. (* 1.4:                  ..        , the window's zalloc jalr *)

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE2 end.
    assert (ENV2 : lx_env mE2 st1 ([(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv1 canary)
      by (eapply (dinit_env_munchH mz mE2); [exact ENV1z| exact MU1| exact WM1| eassumption| left; reflexivity| rewrite E64; lia| lia| lia| lia]).
    assert (HPe2 : RHEAP st1 (([(ps, As, 5968)]) ++ LB) mz) by (destruct ENV1z as (HPx & _); exact HPx).
    assert (PR2 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE2)
      by (eapply (dinit_pres_munchH LB _ m mz mE2 st1 ([(ps, As, 5968)])); [exact PR1z| exact MU1| exact WM1| exact HPe2| left; reflexivity| lia]).
    assert (AGs2 : agree_on (As + 212) (As + 5881) mz mE2)
      by (eapply (dinit_ags_munch mz mz mE2 S As); [exact AGs| exact MU1| exact WM1| lia| lia| lia]).
    pose proof ENV2 as (HPx2 & _ & _ & _ & _ & AUX2 & SPB2 & _ & STK2 & _ & _ & ERR2 & _ & MI2). rewrite E64 in STK2, SPB2. unfold errno_addr in ERR2.
    assert (HPc2 : RHEAP st1 ((ps, As, 5968) :: LB) mE2) by (exact HPx2).
    assert (INs2 : In (ps, As, 5968) ((ps, As, 5968) :: LB)) by (left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st1 (dinitRS_post lv st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.

    (* the window: rt_zalloc(opaque, 32768, 2) *)
    replace (zalloc_s' 65536) with (zalloc_s' (32768 * 2)) by reflexivity.
    eapply (rtz_allocH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE2 st1 [(ps, As, 5968)] LB 32768 2 lo B errv1 canary);
      [ exact ENV2 | rewrite E64; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros pw Aw jkw st2 mP2 errv2 v20 v21 v22 d21 d22 d23 d24 d25 d26 d27 v23 v24 v25 v26 ENV2p HPR2 EFA2 ESO2 BRw CBw.
    change (rtz_n 32768 2) with 65536 in ENV2p, BRw, CBw.
    rewrite E64 in HPR2. cbn [app] in HPR2.
    pose proof ENV2p as (_ & _ & _ & _ & _ & AUXp2 & _ & _ & STp2 & _ & _ & ERRp2 & _ & MIp2). rewrite E64 in STp2. unfold errno_addr in ERRp2.
    cbv beta.
    assert (BUFrw : forall q, Some pw = Some q -> rblock_range Aw 65536 /\ rw_cells usegs mP2 Aw [CB (Z.to_nat 65536) jkw])
      by (intros q _; split; assumption).
    clear BRw CBw.
    change ((pw, Aw, 65536) :: [(ps, As, 5968)]) with ((oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) in ENV2p.
    assert (HPc2p : RHEAP st2 ((oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB) mP2) by (destruct ENV2p as (HPx & _); exact HPx).
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x20c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x20c)%Z)) by (symmetry; rpc).
    assert (PR2p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP2).
    { eapply lx_pres_trans; [exact PR2|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR2| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs2p : agree_on (As + 212) (As + 5881) mz mP2).
    { eapply agree_on_trans; [exact AGs2|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR2); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs2| cbn [blk_addr blk_size fst snd]; lia]. }
    pose proof (BK_refl (Some pw) Aw mP2) as BKrw2p.
    assert (ESOs2 : ps_so st2 = ps_so s) by (rewrite ESO2; exact ESO1).
    assert (EFAs2 : ps_fa st2 = ps_fa s) by (rewrite EFA2; exact EFA1).
    tr_blk HPR2 GA GA2 (ps, As, 5968) INs2. tr_blk HPR2 GD GD2 (ps, As, 5968) INs2. tr_up HPR2 ZS1 ZS2. tr_up HPR2 FR1 FR2.
    clear GA GD ZS1 FR1.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP2) as MU2. pose proof (wmono_refl usegs mP2) as WM2.
    unfold implM. iprefix.
    do 7 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE3 end.
    assert (ENV3 : lx_env mE3 st2 ((oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv2 canary)
      by (eapply (dinit_env_munchH mP2 mE3); [exact ENV2p| exact MU2| exact WM2| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E64; lia| lia| lia| lia]).
    assert (HPe3 : RHEAP st2 (((oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) ++ LB) mP2) by (destruct ENV2p as (HPx & _); exact HPx).
    assert (PR3 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE3)
      by (eapply (dinit_pres_munchH LB _ m mP2 mE3 st2 ((oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)])); [exact PR2p| exact MU2| exact WM2| exact HPe3| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs3 : agree_on (As + 212) (As + 5881) mz mE3)
      by (eapply (dinit_ags_munch mz mP2 mE3 S As); [exact AGs2p| exact MU2| exact WM2| lia| lia| lia]).
    assert (BKrw3 : BK (Some pw) Aw _ mE3)
      by (eapply BK_munch; [exact BKrw2p| exact MU2| exact WM2| intros q E; eapply (buf_disjH st2 (oblk (Some pw) Aw 65536) LB mP2 q Aw S As ps lo); [exact HPc2p| in_ow E| lia| exact CEIL]]).
    pose proof ENV3 as (HPx3 & _ & _ & _ & _ & AUX3 & SPB3 & _ & STK3 & _ & _ & ERR3 & _ & MI3). rewrite E64 in STK3, SPB3. unfold errno_addr in ERR3.
    assert (HPc3 : RHEAP st2 ((oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB) mE3) by (rewrite <- app_assoc in HPx3; cbn [app] in HPx3; exact HPx3).
    assert (INs3 : In (ps, As, 5968) ((oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st2 (dinitRS_post lv st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.

    (* prev: rt_zalloc(opaque, 32768, 2) *)
    eapply (rtz_allocH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE3 st2 ((oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) LB 32768 2 lo B errv2 canary);
      [ exact ENV3 | rewrite E64; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros pp Ap jkp st3 mP3 errv3 v30 v31 v32 d31 d32 d33 d34 d35 d36 d37 v33 v34 v35 v36 ENV3p HPR3 EFA3 ESO3 BRp CBp.
    change (rtz_n 32768 2) with 65536 in ENV3p, BRp, CBp.
    rewrite E64 in HPR3. rewrite <- app_assoc in HPR3. cbn [app] in HPR3.
    pose proof ENV3p as (_ & _ & _ & _ & _ & AUXp3 & _ & _ & STp3 & _ & _ & ERRp3 & _ & MIp3). rewrite E64 in STp3. unfold errno_addr in ERRp3.
    cbv beta.
    assert (BUFrp : forall q, Some pp = Some q -> rblock_range Ap 65536 /\ rw_cells usegs mP3 Ap [CB (Z.to_nat 65536) jkp])
      by (intros q _; split; assumption).
    clear BRp CBp.
    change ((pp, Ap, 65536) :: (oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) with ((oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) in ENV3p.
    assert (HPc3p : RHEAP st3 ((oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB) mP3)
      by (destruct ENV3p as (HPx & _); rewrite <- app_assoc in HPx; cbn [app] in HPx; exact HPx).
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x228)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x228)%Z)) by (symmetry; rpc).
    assert (PR3p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP3).
    { eapply lx_pres_trans; [exact PR3|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR3| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs3p : agree_on (As + 212) (As + 5881) mz mP3).
    { eapply agree_on_trans; [exact AGs3|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR3); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs3| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw3p : BK (Some pw) Aw _ mP3) by (eapply BK_hpres; [exact BKrw3| exact HPR3| intros q E; eapply buf_inH; [exact HPc3| in_ow E]]).
    pose proof (BK_refl (Some pp) Ap mP3) as BKrp3p.
    assert (ESOs3 : ps_so st3 = ps_so s) by (rewrite ESO3; exact ESOs2).
    assert (EFAs3 : ps_fa st3 = ps_fa s) by (rewrite EFA3; exact EFAs2).
    tr_blk HPR3 GA2 GA3 (ps, As, 5968) INs3. tr_blk HPR3 GD2 GD3 (ps, As, 5968) INs3. tr_up HPR3 ZS2 ZS3. tr_up HPR3 FR2 FR3.
    clear GA2 GD2 ZS2 FR2.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP3) as MU3. pose proof (wmono_refl usegs mP3) as WM3.
    unfold implM. iprefix.
    do 7 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE4 end.
    assert (ENV4 : lx_env mE4 st3 ((oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv3 canary)
      by (eapply (dinit_env_munchH mP3 mE4); [exact ENV3p| exact MU3| exact WM3| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E64; lia| lia| lia| lia]).
    assert (HPe4 : RHEAP st3 (((oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) ++ LB) mP3) by (destruct ENV3p as (HPx & _); exact HPx).
    assert (PR4 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE4)
      by (eapply (dinit_pres_munchH LB _ m mP3 mE4 st3 ((oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)])); [exact PR3p| exact MU3| exact WM3| exact HPe4| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs4 : agree_on (As + 212) (As + 5881) mz mE4)
      by (eapply (dinit_ags_munch mz mP3 mE4 S As); [exact AGs3p| exact MU3| exact WM3| lia| lia| lia]).
    assert (BKrw4 : BK (Some pw) Aw _ mE4)
      by (eapply BK_munch; [exact BKrw3p| exact MU3| exact WM3| intros q E; eapply (buf_disjH st3 (oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) LB mP3 q Aw S As ps lo); [exact HPc3p| in_ow E| lia| exact CEIL]]).
    assert (BKrp4 : BK (Some pp) Ap _ mE4)
      by (eapply BK_munch; [exact BKrp3p| exact MU3| exact WM3| intros q E; eapply (buf_disjH st3 (oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) LB mP3 q Ap S As ps lo); [exact HPc3p| in_ow E| lia| exact CEIL]]).
    pose proof ENV4 as (HPx4 & _ & _ & _ & _ & AUX4 & SPB4 & _ & STK4 & _ & _ & ERR4 & _ & MI4). rewrite E64 in STK4, SPB4. unfold errno_addr in ERR4.
    assert (HPc4 : RHEAP st3 ((oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB) mE4) by (rewrite <- app_assoc in HPx4; cbn [app] in HPx4; exact HPx4).
    assert (INs4 : In (ps, As, 5968) ((oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st3 (dinitRS_post lv st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.

    (* head: rt_zalloc(opaque, 32768, 2) *)
    eapply (rtz_allocH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE4 st3 ((oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) LB 32768 2 lo B errv3 canary);
      [ exact ENV4 | rewrite E64; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros ph Ah jkh st4 mP4 errv4 v40 v41 v42 d41 d42 d43 d44 d45 d46 d47 v43 v44 v45 v46 ENV4p HPR4 EFA4 ESO4 BRh CBh.
    change (rtz_n 32768 2) with 65536 in ENV4p, BRh, CBh.
    rewrite E64 in HPR4. rewrite <- app_assoc in HPR4. cbn [app] in HPR4.
    pose proof ENV4p as (_ & _ & _ & _ & _ & AUXp4 & _ & _ & STp4 & _ & _ & ERRp4 & _ & MIp4). rewrite E64 in STp4. unfold errno_addr in ERRp4.
    cbv beta.
    assert (BUFrh : forall q, Some ph = Some q -> rblock_range Ah 65536 /\ rw_cells usegs mP4 Ah [CB (Z.to_nat 65536) jkh])
      by (intros q _; split; assumption).
    clear BRh CBh.
    change ((ph, Ah, 65536) :: (oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)])
      with ((oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) in ENV4p.
    assert (HPc4p : RHEAP st4 ((oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB) mP4)
      by (destruct ENV4p as (HPx & _); rewrite <- app_assoc in HPx; cbn [app] in HPx; exact HPx).
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x244)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x244)%Z)) by (symmetry; rpc).
    assert (PR4p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP4).
    { eapply lx_pres_trans; [exact PR4|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR4| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs4p : agree_on (As + 212) (As + 5881) mz mP4).
    { eapply agree_on_trans; [exact AGs4|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR4); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs4| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw4p : BK (Some pw) Aw _ mP4) by (eapply BK_hpres; [exact BKrw4| exact HPR4| intros q E; eapply buf_inH; [exact HPc4| in_ow E]]).
    assert (BKrp4p : BK (Some pp) Ap _ mP4) by (eapply BK_hpres; [exact BKrp4| exact HPR4| intros q E; eapply buf_inH; [exact HPc4| in_ow E]]).
    pose proof (BK_refl (Some ph) Ah mP4) as BKrh4p.
    assert (ESOs4 : ps_so st4 = ps_so s) by (rewrite ESO4; exact ESOs3).
    assert (EFAs4 : ps_fa st4 = ps_fa s) by (rewrite EFA4; exact EFAs3).
    tr_blk HPR4 GA3 GA4 (ps, As, 5968) INs4. tr_blk HPR4 GD3 GD4 (ps, As, 5968) INs4. tr_up HPR4 ZS3 ZS4. tr_up HPR4 FR3 FR4.
    clear GA3 GD3 ZS3 FR3.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP4) as MU4. pose proof (wmono_refl usegs mP4) as WM4.
    unfold implM. iprefix.
    do 9 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE5 end.
    assert (ENV5 : lx_env mE5 st4 ((oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv4 canary)
      by (eapply (dinit_env_munchH mP4 mE5); [exact ENV4p| exact MU4| exact WM4| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E64; lia| lia| lia| lia]).
    assert (HPe5 : RHEAP st4 (((oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) ++ LB) mP4) by (destruct ENV4p as (HPx & _); exact HPx).
    assert (PR5 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE5)
      by (eapply (dinit_pres_munchH LB _ m mP4 mE5 st4 ((oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)])); [exact PR4p| exact MU4| exact WM4| exact HPe5| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs5 : agree_on (As + 212) (As + 5881) mz mE5)
      by (eapply (dinit_ags_munch mz mP4 mE5 S As); [exact AGs4p| exact MU4| exact WM4| lia| lia| lia]).
    assert (BKrw5 : BK (Some pw) Aw _ mE5)
      by (eapply BK_munch; [exact BKrw4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 (oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) LB mP4 q Aw S As ps lo); [exact HPc4p| in_ow E| lia| exact CEIL]]).
    assert (BKrp5 : BK (Some pp) Ap _ mE5)
      by (eapply BK_munch; [exact BKrp4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 (oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) LB mP4 q Ap S As ps lo); [exact HPc4p| in_ow E| lia| exact CEIL]]).
    assert (BKrh5 : BK (Some ph) Ah _ mE5)
      by (eapply BK_munch; [exact BKrh4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 (oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) LB mP4 q Ah S As ps lo); [exact HPc4p| in_ow E| lia| exact CEIL]]).
    pose proof ENV5 as (HPx5 & _ & _ & _ & _ & AUX5 & SPB5 & _ & STK5 & _ & _ & ERR5 & _ & MI5). rewrite E64 in STK5, SPB5. unfold errno_addr in ERR5.
    assert (HPc5 : RHEAP st4 ((oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB) mE5) by (rewrite <- app_assoc in HPx5; cbn [app] in HPx5; exact HPx5).
    assert (INs5 : In (ps, As, 5968) ((oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st4 (dinitRS_post lv st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.

    (* pending: rt_zalloc(opaque, 16384, 4) *)
    replace (zalloc_s' (32768 * 2)) with (zalloc_s' (16384 * 4)) by reflexivity.
    eapply (rtz_allocH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE5 st4 ((oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) LB 16384 4 lo B errv4 canary);
      [ exact ENV5 | rewrite E64; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros pb Ab jkb st5 mP5 errv5 v50 v51 v52 d51 d52 d53 d54 d55 d56 d57 v53 v54 v55 v56 ENV5p HPR5 EFA5 ESO5 BRb CBb.
    change (rtz_n 16384 4) with 65536 in ENV5p, BRb, CBb.
    rewrite E64 in HPR5. rewrite <- app_assoc in HPR5. cbn [app] in HPR5.
    cbv beta.
    assert (BUFrb : forall q, Some pb = Some q -> rblock_range Ab 65536 /\ rw_cells usegs mP5 Ab [CB (Z.to_nat 65536) jkb])
      by (intros q _; split; assumption).
    clear BRb CBb.
    change ((pb, Ab, 65536) :: (oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)])
      with ((oblk (Some pb) Ab 65536 ++ oblk (Some ph) Ah 65536 ++ oblk (Some pp) Ap 65536 ++ oblk (Some pw) Aw 65536) ++ [(ps, As, 5968)]) in ENV5p.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x268)%Z))) with (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x268)%Z)) by (symmetry; rpc).
    assert (PR5p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP5).
    { eapply lx_pres_trans; [exact PR5|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR5| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs5p : agree_on (As + 212) (As + 5881) mz mP5).
    { eapply agree_on_trans; [exact AGs5|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR5); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs5| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw5p : BK (Some pw) Aw _ mP5) by (eapply BK_hpres; [exact BKrw5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_ow E]]).
    assert (BKrp5p : BK (Some pp) Ap _ mP5) by (eapply BK_hpres; [exact BKrp5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_ow E]]).
    assert (BKrh5p : BK (Some ph) Ah _ mP5) by (eapply BK_hpres; [exact BKrh5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_ow E]]).
    assert (ESOs5 : ps_so st5 = ps_so s) by (rewrite ESO5; exact ESOs4).
    assert (EFAs5 : ps_fa st5 = ps_fa s) by (rewrite EFA5; exact EFAs4).
    tr_blk HPR5 GA4 GA5 (ps, As, 5968) INs5. tr_blk HPR5 GD4 GD5 (ps, As, 5968) INs5. tr_up HPR5 ZS4 ZS5. tr_up HPR5 FR4 FR5.
    clear GA4 GD4 ZS4 FR4.
    (* M1's answer, the five blocks: W5's deflateInit tail from         at their addresses *)
    apply implM_ret.
    lazymatch goal with |- evt _ _ ?msx =>
      assert (TL : implM usegs (mret (Some (ps, pw, pp, ph, pb))) st5
                     (deflateInit_postGAS lv st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m
                        As Aw Ap Ah Ab) msx) end.
    { exact (dinitGAS_tail FREE HND HBR HBD HFRAME HTRI lv st Hlv Hst ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m s LB S ni ai ti no ao to p1 p2 lo B canary
               ps As jkz mz (Some pw) (Some pp) (Some ph) (Some pb) Aw Ap Ah Ab jkw jkp jkh jkb mP2 mP3 mP4 mP5 st5 errv5 dt0 p30 adl0 resv0
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               SIF LOSP SP16 FRM ENV5p PR5p ESOs5 EFAs5 (unbox _ CBXz) HZz (unbox _ BRX) AGs5p
               BKrw5p BKrp5p BKrh5p BUFrw BUFrp BUFrh BUFrb GA5 GD5 ZS5 FR5). }
    exact (implM_ret_inv _ _ _ _ TL).
  Qed.
End DINITR.
End WithCeiling0.
