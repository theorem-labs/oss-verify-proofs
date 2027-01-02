(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_a_codelens1A.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_a_codelens1A.v, source md5
  , mover md5                                  *)
(* reloc-w5rta f2dd84ffc048d191ed56800d39bffb78 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_a_dist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.P.Z_infl_a_lenlens1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_MATCH1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_TABLE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENLENS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_CODELENS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_CODELENS11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_tableA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenlens1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenlensA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Opaque inflate_table.

(* [A14] g-residue 11-11: the 1.4 CODELENS frame = the keystone's islots (Z_infl_defsA) with the two cells the arm
   stores: left at +112 (                     ) and the shadow of &nlen at +504 (                     ).  1.3.1's arm
   used the junk slots 0 / 8 / 16 instead. *)
Definition islotsC (L : ilay) (flush Fr : Z) (r : iregs) (retw v488 : word) (c112 c504 : cell) (j0 j512 j520 : list byte) : list cell :=
  let st := il_As L in let sm := il_S L in
  [CB 8 j0; C8 (wz (sm + 32)); C8 (wz (st + 32)); C8 (wz (st + 68)); C8 (wz (st + 680)); C8 (wz (st + 88));
   C8 (wz (st + 80)); C8 (wz (Fr + 32)); C8 (wz (st + 7168)); C8 (wz st); C8 (wz (st + 1384)); C8 (wz (st + 808));
   C8 (wz (st + 160)); C8 (wz (st + 24)); c112; C8 (wz (st + 140)); C8 (wz (st + 144)); C8 (wz (st + 152));
   C8 (wz (st + 148)); C8 (wz (st + 76)); C8 (wz (st + 7160)); C8 (wz (flush + -5)); C8 (wz (st + 136)); C8 (wz (st + 120));
   C8 (wz (st + 128)); C8 (wz (st + 112)); C8 (wz (st + 156)); C8 (wz (st + 116)); C8 (wz (sm + 48)); C8 (wz flush);
   C8 (wz (st + 7164)); C8 (wz (st + 72)); C8 (wz (sm + 40)); C8 (wz (st + 96)); C8 (wz (sm + 24)); C8 (wz (sm + 8));
   C8 retw; C8 (wz (st + 48)); C8 (wz (Z.shiftr (sm + 32) 3 + SHB)); C8 (wz (Z.shiftr (sm + 8) 3 + SHB)); C8 (wz (Z.shiftr (st + 96) 3 + SHB)); C8 (wz (Z.shiftr sm 3 + SHB));
   C8 (wz (ir_in r)); C8 (wz (sm + 96)); C8 (wz (st + 12)); C8 (wz (Z.shiftr (sm + 24) 3 + SHB)); C8 (wz (Z.shiftr (st + 104) 3 + SHB)); C8 (wz (st + 104));
   C8 (wz (st + 16)); C8 (wz (st + 40)); C8 (wz (st + 168)); C8 (wz (st + 8)); C8 (wz Fr); C8 (wz (il_NO L + ir_put r));
   C8 (wz (ir_out r)); C8 (wz 18446744073709535436); C8 (wz (Z.shiftr (st + 8) 3 + SHB)); C8 (wz (st + 28)); C8 (wz (st + 108)); C8 (wz 16209);
   C8 (wz (st + 56)); C8 v488; C8 (wz (il_NI L + ir_next r)); c504; CB 8 j512; CB 8 j520;
   C8 (wz Fr)].

Definition c240_of (o : option Z) (j240 : list byte) : cell := match o with Some v => C8 (wz v) | None => CB 8 j240 end.
Definition b240_of (o : option Z) (j240 : list byte) : list byte := match o with Some v => le8 (wz v) | None => j240 end.

Lemma islotsC_recast : forall L fl Fr r retw v488 a b j0 j512 j520 (m : mem) A,
  rw_cells asegs m A (islotsC L fl Fr r retw v488 (C8 a) (C8 b) j0 j512 j520) ->
  rw_cells asegs m A (islots L fl Fr r retw v488 b j0 (le8 a) j512 j520).
Proof.
  intros L fl Fr r retw v488 a b j0 j512 j520 m A H. apply (rw_cells_recast m A _ _ H).
  - destruct H as [[W _] _]. revert W. unfold islots, islotsC. cbv zeta. cbn [cells_wf cell_wf]; rewrite !length_le8; tauto.
  - unfold islots, islotsC. cbv zeta. reflexivity.
Qed.

(* [A14] the arm's frame, anchored at the arm entry's regs r: 1.4 keeps the CURRENT next in +496 (it reloads and
   stores it around every pull), so o = Some nx pins that slot to nx, the current next; None leaves it open (the
   16-repeat loop keeps next in t4 until        ).  left at +112 is r's (no output in CODELENS); the shadow of &nlen
   is at +504 *)
Definition next_pin (o240 : option Z) (r0 r : iregs) : Prop := match o240 with Some nx => ir_next r0 = nx | None => True end.
Definition iframeC (nl : Z) (o240 : option Z) (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j512 j520, ((ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r) /\ next_pin o240 r0 r)
    /\ rw_cells asegs m (ix_spb X)
         (islotsC (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3))
            (C8 (wz (ir_left r))) (C8 (wz (Z.shiftr (il_As (ix_L X) + 148) 3 + SHB))) j0 j512 j520).
Definition IMEMc {ALLOC : allocator} (nl : Z) (o240 : option Z) := IMEMg (iframeC nl o240).
Definition IMEMc_intro {ALLOC : allocator} (nl : Z) (o240 : option Z) := IMEMg_intro (iframeC nl o240).

Lemma IMEMc_regs {ALLOC : allocator} : forall nl X s c r r' m, IMEMc nl None X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ir_left r' = ir_left r ->
  IMEMc nl None X (mkW s c r') m.
Proof.
  intros nl X s c r r' m (HF & HR) E22 E2 E3 E4 E5. unfold IMEMc, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & j0 & j512 & j520 & ((F1 & F2 & F3 & F4) & _) & HF). exists r0, j0, j512, j520.
  rewrite E22, E2, E3, E4, E5. split; [split; [repeat split; assumption| exact I]| exact HF].
Qed.

(* [A14] the arm's exits to DISPATCH carry the dispatch-head frame (IMEMJ, 488 / 504 open): 1.4 leaves +504 dirty *)
Lemma iframeJ_of_C : forall X r r0 a b j0 j512 j520 (m : mem),
  ir_in r0 = ir_in r -> ir_out r0 = ir_out r -> ir_put r0 = ir_put r -> ir_ret r0 = ir_ret r -> ir_next r0 = ir_next r ->
  rw_cells asegs m (ix_spb X) (islotsC (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3))
                                (C8 a) (C8 b) j0 j512 j520) -> iframeJ X r m.
Proof.
  intros X r r0 a b j0 j512 j520 m E1 E2 E3 E4 E5 H. exists (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), b, j0, (le8 a), j512, j520.
  pose proof (islotsC_recast _ _ _ _ _ _ _ _ _ _ _ _ _ H) as H'. unfold islots in H' |- *. cbv zeta in H' |- *.
  rewrite E1, E2, E3, E4, E5 in H'. exact H'.
Qed.
Lemma IMEMJ_of_IMEMc {ALLOC : allocator} : forall nl X s c r r' m, IMEMc nl (Some (ir_next r')) X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> ir_ret r' = ir_ret r -> IMEMJ X (mkW s c r') m.
Proof.
  intros nl X s c r r' m (HF & HR) G1 G2 G3 G4. unfold IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite G3; exact HR].
  destruct HF as (r0 & j0 & j512 & j520 & ((F1 & F2 & F3 & F4) & F5) & HF). cbn [next_pin] in F5.
  eapply (iframeJ_of_C X r' r0 _ _ j0 j512 j520 m); [congruence| congruence| congruence| congruence| exact F5| exact HF].
Qed.
Lemma IMEML_of_IMEMc {ALLOC : allocator} : forall nl o X s c r r' m, IMEMc nl o X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> IMEML X (mkW s c r') m.
Proof.
  intros nl o X s c r r' m (HF & HR) E22 E2 E4. unfold IMEMc, IMEML, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & j0 & j512 & j520 & ((F1 & F2 & F3 & F4) & _) & HF).
  exists r0, (wz (ir_ret r0)), (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), (wz (Z.shiftr (il_As (ix_L X) + 148) 3 + SHB)), j0,
    (le8 (wz (ir_left r))), j512, j520.
  rewrite E22, E2, E4. split; [exact F1| split; [exact F2| split; [exact F3|]]]. exact (islotsC_recast _ _ _ _ _ _ _ _ _ _ _ _ _ HF).
Qed.

Section KC.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition ILOOPc (nl : Z) (o240 : option Z) (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEMc nl o240 X w m /\ ART RT Σ m.

Lemma ILOOPc_intro : forall nl o240 X w Σ pc x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F (fc : fcsr0) m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x21 = wz SHB ->
  IMEMc nl o240 X w m -> ART RT Σ m ->
  ILOOPc nl o240 X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOPc. eexists. split; [reflexivity| split; assumption]. Qed.

Lemma ILOOPc_regs : forall nl X s c r r' Σ pc q ms, ILOOPc nl None X (mkW s c r) Σ pc q ms ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ir_left r' = ir_left r ->
  ILOOPc nl None X (mkW s c r') Σ pc q ms.
Proof.
  intros nl X s c r r' Σ pc q ms (m & E & HM & HA) E22 E2 E3 E4 E5. exists m. split; [exact E|]. split; [| exact HA].
  eapply IMEMc_regs; [exact HM| assumption..].
Qed.
End KC.

Ltac iarm_openc HL :=
  let m := fresh "m" in let r0 := fresh "r0" in
  let j240 := fresh "j240" in let j512 := fresh "j512" in let j520 := fresh "j520" in
  let F1 := fresh "Fin" in let F2 := fresh "Fout" in let F3 := fresh "Fput" in let F4 := fresh "Fret" in
  let FRM := fresh "FRM" in let SAV := fresh "SAV" in let FAK := fresh "FAK" in let STK := fresh "STK" in let ZS := fresh "ZS" in let ST := fresh "ST" in
  let ZSH := fresh "ZSH" in let IN := fresh "IN" in let OUT := fresh "OUT" in let MI := fresh "MI" in let CPA := fresh "CPA" in let WM0 := fresh "WM0" in let HA := fresh "HA" in
  let F5 := fresh "Fnext" in
  destruct HL as (m & -> & ((r0 & j240 & j512 & j520 & ((F1 & F2 & F3 & F4) & F5) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0) & HA);
  unfold islotsC in FRM; cbv zeta in FRM; cbn [c240_of] in FRM; cbn [next_pin] in F5; rewrite F1, F2, F3, F4 in FRM; try rewrite F5 in FRM; clear F1 F2 F3 F4;
  unfold iout in OUT; cbn [w_s w_c w_r] in *.

Ltac ma_close_imemc RT AF m c :=
  lazymatch goal with |- IMEMc ?nl ?o ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA (IMEMc_intro nl o)
    ltac:(idtac; lazymatch goal with |- iframeC _ _ _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 3 eexists;
          split; [cbn [next_pin]; ired; repeat split; first [reflexivity| assumption| congruence| lia] | unfold islotsC; cbv zeta; ired; close_cells FRM] end end end)
  end end.

(* [A14] the exits to DISPATCH: the dispatch-head frame (IMEMJ), from a frame whose next slot holds the current next *)
Ltac ma_close_imemJ_C RT AF m c :=
  lazymatch goal with |- IMEMJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMJ_intro
    ltac:(idtac; lazymatch goal with |- iframeJ _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          eapply (iframeJ_of_C X r' (irset_next r' (ir_next rr)));
          [ired; reflexivity| ired; reflexivity| ired; reflexivity| ired; reflexivity| ired; first [reflexivity| assumption| congruence| lia]|];
          unfold islotsC; cbv zeta; ired; close_cells FRM end end end)
  end end.

Definition PC_CL_B : Z := 0xa08a0.
Definition PC_CL_P1 : Z := 0xa08f4.
Definition PC_CL_J : Z := 0xa0978.
Definition PC_CL_X : Z := 0xa0ca8.

Section A_CL1.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* [A14] g-residue 11-11: the registers of 1.4's CODELENS loop, read off        ..        (                   *.md):
   t0 = mask, a6 = lencode, a5 = nlen + ndist, a4 = shadow(&have), s10 = shadow(&ndist), and the homes ra = As + 8,
   a0 = Fr, t5 = shadow(As + 8), t6 = As + 108 (both reloaded after every pull).  left is in the frame (+112), the
   current next in the frame (+496).  r0 is kept as a parameter (1.3.1 kept left in t5). *)
Definition CLK (X : ictx) (s : inflate_state) (r0 : iregs) (q : iscrh) : Prop :=
  h5 q = wz (Z.ones (is_lenbits s)) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h15 q = wz (is_nlen s + is_ndist s)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h26 q = wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108)
  (* [A14] a2 = nlen: loaded at the arm entry (lw a2 at        ), never written in the arm, the first call's third argument *)
  /\ h12 q = wz (is_nlen s).

(* at B (       ): a7 = the lengths read (state have), t3 = a copy of next, t2 = s11 = the input left, s3 / s4 *)
Definition CLB (X : ictx) (s : inflate_state) (r : iregs) (hv : Z) (q : iscrh) : Prop :=
  CLK X s r q /\ h17 q = wz hv /\ h28 q = wz (il_NI (ix_L X) + ir_next r) /\ h7 q = wz (ir_have r)
  /\ h19 q = wz (ir_bits r) /\ h20 q = wz (ir_hold r) /\ h27 q = wz (ir_have r).

(* at X (       ): the homes; t4 / t3 / t2 are reloaded there (left from +112) *)
Definition CLX (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (il_As (ix_L X) + 8) /\ h19 q = wz (ir_bits r) /\ h20 q = wz (ir_hold r) /\ h27 q = wz (ir_have r)
  /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) /\ h31 q = wz (il_As (ix_L X) + 108)
  (* [A14] the first call takes a2 = nlen (loaded at the arm entry) and keeps s10 = shadow(&ndist) for the second call's check *)
  /\ h12 q = wz (is_nlen s) /\ h26 q = wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB).

Definition DECJc (nl : Z) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r0 r : iregs) (p : codeptr) (index need : Z -> Z) (pcj : Z)
    (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, DECODE_k 8 p index need (mkW s c r) = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ dchk 8 c index need (ctab_size p) (code_at s p) r = Some r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31))
                  /\ ILOOPc RT nl (Some (ir_next r1)) X (mkW s c r0) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, DECODE_k 8 p index need (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31)) /\ ILEAVE RT X (mkW s c r1) Σ ms').

(* at J (       ): t4 = the index, a3 = its bits, t1 = bits, s11 = have, s4 = hold *)
Definition cl_QJ (X : ictx) (s : inflate_state) (r0 r1 : iregs) (q : iscrh) : Prop :=
  let i := dec_idx1 (is_lenbits s) (ir_hold r1) in
  h29 q = wz i /\ h13 q = wz (code_bits (code_at s (is_lencode s) i))
  /\ h6 q = wz (ir_bits r1) /\ h27 q = wz (ir_have r1) /\ h20 q = wz (ir_hold r1)
  /\ h17 q = wz (is_have s) /\ CLK X s r0 q.

Definition PC_CL_V : Z := 0xa09a0.
Definition PC_CL_N : Z := 0xa09e8.
Definition PC_CL_T : Z := 0xa0c34.

(* at V / N (        /        ): t2 = the code's value *)
Definition cl_QV (X : ictx) (s : inflate_state) (r0 r1 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h7 q = wz (code_val e) /\ h13 q = wz (code_bits e)
  /\ h6 q = wz (ir_bits r1) /\ h27 q = wz (ir_have r1) /\ h20 q = wz (ir_hold r1)
  /\ h17 q = wz (is_have s) /\ CLK X s r0 q.

Lemma clA_J : forall X s c r r1 Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r1)) X (mkW s c r) Σ PC_CL_J q ms -> cl_QJ X s r r1 q -> ix_ok X -> IΣ RT X Σ ->
  0 <= dec_idx1 (is_lenbits s) (ir_hold r1) < ctab_size (is_lencode s) -> cp_ofs_ok (is_lencode s) ->
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  evt asegs (fun ms' => exists q', ILOOPc RT (is_nlen s) (Some (ir_next r1)) X (mkW s c r) Σ (if code_val e <? 16 then PC_CL_V else PC_CL_N) q' ms' /\ cl_QV X s r r1 q') ms.
Proof.
  intros X s c r r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS RI CPO.
  unfold cl_QJ, CLK in HQ. hred_in HQ.
  destruct HQ as (E29 & E13 & E6 & E27 & E20 & E17 & (E5 & E16 & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E12)). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as (_ & _ & _ & _ & [_ ST] & _ & _ & _ & MI & _). cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY].
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i CPO RI ltac:(lia)) as
    CPR.
  zhide. unfold PC_CL_J.
  zs. rewrite (Z.shiftl_mul_pow2 i 2) by lia. change (2^2) with 4. zs. zs.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i 2 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i *
    4 + 2) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD. zs. if_false.
  pose proof (code_rd_valA (ALLOC := ALLOC) m (ix_L X) s p i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 * i +
    2)) MI Gc CPO RI ltac:(f_equal; lia)) as RD.
  fold e in RD. zs. rewrite zx16_small by lia. clear RD. zs.
  zs. br_cases K.
  - replace (code_val e <? 16) with false by (symmetry; apply Z.ltb_ge; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]|].
    unfold cl_QV, CLK. hred. fold p n i e. repeat split; try reflexivity; ireg.
  - replace (code_val e <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]|].
    unfold cl_QV, CLK. hred. fold p n i e. repeat split; try reflexivity; ireg.
Qed.

Lemma shl32_shr31' : forall x, 0 <= x < 2^32 -> Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 31 = 2 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2^32) with (2 * 2^31). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

(* [A14] g-residue 11-11: the 1.4 pcs read off the code (the link map had rotated 16 / 17 / 18): the bodies after
   each repeat's NEEDBITS, and each NEEDBITS loop's pull (16 keeps next in t4; 17 / 18 reload it from +496) *)
Definition PC_CL_N16 : Z := 0xa0b5c.
Definition PC_CL_N17 : Z := 0xa0b34.
Definition PC_CL_N18 : Z := 0xa0bb0.
Definition PC_CL_P16 : Z := 0xa0a8c.
Definition PC_CL_P17 : Z := 0xa0a20.
Definition PC_CL_P18 : Z := 0xa0af0.
Definition cl_pcx (val : Z) : Z := if val =? 16 then PC_CL_N16 else if val =? 17 then PC_CL_N17 else PC_CL_N18.

Definition NBJc (nl : Z) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r r1 : iregs) (n pcx : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r2 q', NEEDBITS n (mkW s c r1) = ARun tt (mkW s c r2)
                   /\ ((r2 = r1 /\ n <= ir_bits r1) \/ (r2 = pullr c r1 /\ 0 < ir_have r1 /\ ir_bits r1 < n <= ir_bits r1 + 8))
                   /\ ILOOPc RT nl (Some (ir_next r2)) X (mkW s c r) Σ pcx q' ms' /\ Q r2 q')
    \/ (exists r2, NEEDBITS n (mkW s c r1) = ALeave (mkW s c r2) /\ (r2 = r1 \/ r2 = pullr c r1) /\ ILEAVE RT X (mkW s c r2) Σ ms').

(* [A14] after the repeat's NEEDBITS (N16         / N17         / N18        ): the current next is in t6 for 16
   (its pull loop uses t6, reloaded at        ) and in t4 for 17 / 18, where t6 is still the home As + 108 *)
Definition cl_QN (X : ictx) (s : inflate_state) (r0 r1 r2 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h6 q = wz (ir_bits r2) /\ h27 q = wz (ir_have r2) /\ h20 q = wz (ir_hold r2)
  /\ h13 q = wz (code_bits e) /\ h17 q = wz (is_have s)
  /\ (if code_val e =? 16 then h31 q = wz (il_NI (ix_L X) + ir_next r2)
      else h29 q = wz (il_NI (ix_L X) + ir_next r2) /\ h31 q = wz (il_As (ix_L X) + 108))
  /\ h5 q = wz (Z.ones (is_lenbits s)) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h15 q = wz (is_nlen s + is_ndist s)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h26 q = wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h12 q = wz (is_nlen s).

End A_CL1.
