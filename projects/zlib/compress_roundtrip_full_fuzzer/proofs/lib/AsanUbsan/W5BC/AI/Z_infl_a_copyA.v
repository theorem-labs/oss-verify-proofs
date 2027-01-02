(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                          md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_a_copyA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_a_copyA.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_a_copyA.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.P.Z_infl_a_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_COPY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_checkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.BI.Z_infl_a_copydefA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_storedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Import Z_infl_c_pure.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma wz_land64 : forall x, wz x = wz (Z.land x 18446744073709551615).
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. symmetry. apply
  S13.Lib.ZBridge.Z_to_bv_mod64. Qed.

Lemma cell_upd_C8_CB : forall cs k w, cells_wf cs -> cell_at cs k = Some (C8 w) ->
  cells_wf (cell_upd cs k (CB 8 (le8 w))) /\ cells_bytes (cell_upd cs k (CB 8 (le8 w))) = cells_bytes cs.
Proof.
  induction cs as [|c cs IH]; intros k w WF H; [discriminate H|].
  cbn [cell_at] in H. cbn [cell_upd]. destruct (Nat.eqb k 0).
  - injection H as ->. destruct WF as [_ WF]. split; [split; [apply length_le8| exact WF]| reflexivity].
  - destruct (Nat.ltb k (csize c)); [discriminate H|]. destruct WF as [W1 WF]. destruct (IH _ _ WF H) as [A B].
    split; [split; [exact W1| exact A]|]. cbn [cells_bytes]. rewrite B. reflexivity.
Qed.
Lemma rw_cells_C8_to_CB : forall (m : mem) A cs k w, rw_cells bsegs m A cs -> cell_at cs k = Some (C8 w) ->
  rw_cells bsegs m A (cell_upd cs k (CB 8 (le8 w))).
Proof.
  intros m A cs k w H E. destruct (cell_upd_C8_CB cs k w (proj1 (proj1 H)) E) as [W B].
  exact (rw_cells_recast m A cs _ H W B).
Qed.

(* [B14 build b5zr10] g-residue             cpf_cells is the keystone's 1.4 islots with the copy's bits spill at slot
   320 (                       ; 1.3.1 328), retw = ret, v512 = (As + 108) >> 3; 6 junk lists.  The copy call states
   carry 1.4's COPY registers (       ..       ): s3 = n, s4 = shadow(As + 108), s6 = have, s9 = next, s10 = n. *)
Definition cpf_cells (X : ictx) (r : iregs) (j0 j8 j16 j232 j544 j552 : list byte) : list cell :=
  let st := il_As (ix_L X) in let sm := il_S (ix_L X) in let Fr := ix_Fr X in let flush := ix_flush X in let L := ix_L X in
  [CB 8 j0; CB 8 j8; CB 8 j16; C8 (wz (sm + 32)); C8 (wz (st + 32)); C8 (wz (st + 68));
   C8 (wz (st + 680)); C8 (wz (st + 80)); C8 (wz (st + 88)); C8 (wz (st + 7168)); C8 (wz (st + 7160)); C8 (wz (st + 1384));
   C8 (wz (st + 808)); C8 (wz (st + 160)); C8 (wz (st + 24)); C8 (wz (st + 144)); C8 (wz (st + 140)); C8 (wz (st + 76));
   C8 (wz (st + 152)); C8 (wz (st + 148)); C8 (wz (Fr + 32)); C8 (wz (st + 116)); C8 (wz (flush + -5)); C8 (wz (st + 112));
   C8 (wz (st + 136)); C8 (wz (st + 120)); C8 (wz (st + 128)); C8 (wz (st + 7164)); C8 (wz (sm + 48)); CB 8 j232;
   C8 (wz (sm + 40)); C8 (wz (st + 72)); C8 (wz (st + 96)); C8 (wz (ir_ret r)); C8 (wz (st + 48)); C8 (wz (Z.shiftr (sm + 32) 3 + SHB));
   C8 (wz (Z.shiftr (sm + 8) 3 + SHB)); C8 (wz (Z.shiftr (st + 96) 3 + SHB)); C8 (wz (Z.shiftr sm 3 + SHB)); C8 (wz (sm + 24)); C8 (wz (ir_bits r)); C8 (wz (sm + 96));
   C8 (wz (st + 12)); C8 (wz (ir_in r)); C8 (wz (st + 40)); C8 (wz st); C8 (wz flush); C8 (wz (Z.shiftr (st + 104) 3 + SHB));
   C8 (wz (st + 104)); C8 (wz (sm + 8)); C8 (wz (st + 16)); C8 (wz Fr); C8 (wz (Z.shiftr (sm + 24) 3 + SHB)); C8 (wz (ir_out r));
   C8 (wz (st + 156)); C8 (wz 18446744073709535436); C8 (wz (st + 28)); C8 (wz (-1 - (st + 168))); C8 (wz (il_NO L + ir_put r)); C8 (wz (st + 168));
   C8 (wz (st + 8)); C8 (wz 16209); C8 (wz (ir_left r)); C8 (wz (Z.shiftr (st + 8) 3 + SHB)); C8 (wz (Z.shiftr (st + 108) 3)); C8 (wz (st + 108));
   C8 (wz (st + 56)); C8 (wz (il_NI L + ir_next r)); CB 8 j544; CB 8 j552; C8 (wz Fr)].
Definition cframe (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists j0 j8 j16 j232 j544 j552, rw_cells bsegs m (ix_spb X) (cpf_cells X r j0 j8 j16 j232 j544 j552).

Definition CPM {ALLOC : allocator} := IMEMg cframe.
Definition CPM_intro {ALLOC : allocator} := IMEMg_intro cframe.

Ltac cp_close_cpm RT AF m c :=
  lazymatch goal with |- CPM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA CPM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 6 eexists; unfold cpf_cells; cbv zeta; ired; close_cells FRM end)
  end end.

Ltac cp_close_imemj RT AF m c :=
  lazymatch goal with |- IMEMJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMJ_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ =>
            let F2 := fresh "FRM" in
            pose proof (rw_cells_C8_to_CB m1 _ _ 320%nat _ FRM eq_refl) as F2; clear FRM; cbn [cell_upd csize Nat.eqb Nat.sub] in F2;
            lazymatch type of F2 with context [CB 8 (le8 ?w)] =>
              exists (Z_to_bv 64 (Z.shiftr (il_As (ix_L X) + 108) 3)); do 4 eexists; exists (le8 w); do 2 eexists end;
            unfold iframe_cells, islots; cbv zeta; ired; close_cells F2 end)
  end end.

Section B_COPY.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.

Definition CPCALL_st (X : ictx) (r : iregs) (x6 x7 x13 x14 x16 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_COPY_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (ir_bits r)) x6 x7 (ix_sp X) (wz (ix_spb X))
          (wz (il_NO (ix_L X) + ir_put r)) (wz (il_NI (ix_L X) + ir_next r)) (wz 1) x13 x14 (wz (il_As (ix_L X) + 8)) x16 (wz (ir_have r))
          (wz (il_S (ix_L X))) (wz 1) (wz (Z.shiftr (il_As (ix_L X) + 108) 3 + SHB)) (wz SHB) (wz (ir_have r)) (wz (ir_hold r)) (wz (shad (ix_Fr X)))
          (wz (il_NI (ix_L X) + ir_next r)) (wz 1) (wz (ix_Fr X)) x28 x29 x30 x31)
     F (wz e_asan_memcpy) fc None m (seg_rom bsegs).

Definition CPRET_st (X : ictx) (r : iregs) (v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_COPY_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X))
          v a1 a2 a3 a4 a5 a6 a7
          (wz (il_S (ix_L X))) (wz 1) (wz (Z.shiftr (il_As (ix_L X) + 108) 3 + SHB)) (wz SHB) (wz (ir_have r)) (wz (ir_hold r)) (wz (shad (ix_Fr X)))
          (wz (il_NI (ix_L X) + ir_next r)) (wz 1) (wz (ix_Fr X)) t3 t4 t5 t6)
     F (wz PC_COPY_RET) fc None m (seg_rom bsegs).

Definition CPM5 (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (bs : list byte) (m : mem) : Prop :=
  cframe X r m /\ isaved X m /\ ifake X m /\ stk bsegs m (ix_lo X) (ix_spb X)
  /\ IREP haII bsegs m (ix_L X) s c /\ zsh bsegs m (il_S (ix_L X)) 14 /\ iin m X
  /\ u8arr bsegs m (il_NO (ix_L X)) bs
  /\ mem_inv bsegs m /\ agree_on (CP X) (ix_m0 X) m /\ wmono bsegs (ix_m0 X) m.

Definition CFPOST (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (ms' : machine_state) : Prop :=
  (is_length s = 0 /\ IHEAD RT X (mkW (iset_mode s TYPE) c r) Σ ms')
  \/ (is_length s <> 0 /\ cpy_n s r = 0 /\ ILEAVE RT X (mkW s c r) Σ ms')
  \/ (is_length s <> 0 /\ ir_have r = 1 /\ ir_left r = 1 /\
      exists x6 x7 x13 x14 x16 x28 x29 x30 x31 F (fc : fcsr0) m', ms' = CPCALL_st X r x6 x7 x13 x14 x16 x28 x29 x30 x31 F fc m' /\ CPM X (mkW s c r) m' /\ ART RT Σ m').

Local Ltac ul2 := unfold RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

Lemma za_same_refl0 : forall Σ, za_same RT Σ Σ 0.
Proof. intros. unfold za_same. repeat split; first [lia | exact (fun _ h => h)]. Qed.

End B_COPY.
