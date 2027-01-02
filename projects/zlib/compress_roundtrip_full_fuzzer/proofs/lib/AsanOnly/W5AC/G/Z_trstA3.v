(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 (          s1: the hidden-premise line, per text; red with ROOM : hid (..) in my twin once Z_trstA2 builds); source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trstA3.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trstA3.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 6e1150e6d61c43735a3fcff9e6b62522 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] | solve [ unfold hid in *; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation G_BV L := (wz (Z.shiftr (dl_As L + 5940) 3)) (only parsing).
Local Notation G_BB L := (wz (Z.shiftr (dl_As L + 5936) 3)) (only parsing).
Local Notation G_PD L := (wz (Z.shiftr (dl_As L + 40) 3)) (only parsing).
Local Notation G_PB L := (wz (Z.shiftr (dl_As L + 16) 3)) (only parsing).
Local Notation H_BV L := (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (only parsing).
Local Notation H_BB L := (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (only parsing).

Definition ST_X36 : Z := (symaddr (Symbols.Asan.s_send_tree + 0x708)%Z).
Definition ST_TAILS : Z := (symaddr (Symbols.Asan.s_send_tree + 0x9c0)%Z).

Lemma land16_x : forall x, 0 <= x < 65536 -> Z.land (65535 + (x + 3) + -2) 65535 = x.
Proof.
  intros x Hx. change 65535 with (Z.ones 16) at 2. rewrite Z.land_ones by lia. change (2 ^ 16) with 65536.
  replace (65535 + (x + 3) + -2) with (x + 1 * 65536) by lia. rewrite Z.mod_add by lia. apply Z.mod_small. exact Hx.
Qed.
Lemma cnt36_eqm : forall cnt, (65535 + cnt + -2) mod 2^16 = (cnt - 3) mod 2^16.
Proof. intros. replace (65535 + cnt + -2) with (cnt - 3 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.
Lemma wrap16_eqm16 : forall V V', V' mod 2^16 = V mod 2^16 -> wrap16 V' = wrap16 V.
Proof. intros V V' H. rewrite !wrap16_mod. exact H. Qed.
Lemma nbv_eqm : forall BB k V V', V' mod 2^16 = V mod 2^16 -> nbv BB k V' = nbv BB k V.
Proof. intros BB k V V' H. unfold nbv. rewrite (wrap16_eqm16 V V' H). reflexivity. Qed.
Lemma sbF_PB_eqm : forall PB PD BB BV V V' l, V' mod 2^16 = V mod 2^16 -> sbF_PB PB PD BB BV V' l = sbF_PB PB PD BB BV V l.
Proof. intros. unfold sbF_PB. rewrite (nbv_eqm BB BV V V' H). reflexivity. Qed.
Lemma sbF_BB_eqm : forall BB BV V V' l, V' mod 2^16 = V mod 2^16 -> sbF_BB BB BV V' l = sbF_BB BB BV V l.
Proof. intros. unfold sbF_BB. rewrite (nbv_eqm BB BV V V' H), (wrap16_eqm16 V V' H). reflexivity. Qed.

Definition astT_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (T mcp1 n1 nextlen curlen : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x12 x16 x17 x19 x22 x24 x25 x26 x28 x29 x31 wbb m',
    ms' = MS (astR L T mcp1 x1 x5 x6 x7 (wz nextlen) (wz n1) x12 x16 x17 x19 x22 x24 x25 x26 (wz curlen) x28 x29 x31 sp gp tp) F (wz ST_TAILZ) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Section STC.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition astC36_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (T mcp1 n1 nextlen curlen cnt : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x16 x19 x22 x26 x31 w m',
    ms' = MS (astR L T mcp1 (G_BV L) x5 x6 x7 (wz nextlen) (wz n1) (wz BV) x16 (H_BB L) x19 x22 (G_PD L) (G_PB L)
                x26 (wz curlen) (H_BV L) (wz cnt) x31 sp gp tp) F (wz ST_X36) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma astC36 : forall (s : deflate_state) (bfc bdl : arr) (T mcp1 n1 nextlen curlen cnt V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x5 x6 x12 x16 x17 x19 x22 x26 x28 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get bfc 16 -> l = arr_get bdl 16 ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m0 (bv_unsigned sp + 8) (ast_slots L) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 4 * lbG <= bv_unsigned sp -> bv_unsigned sp + 160 <= 2^47 ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 65536 -> 0 <= l <= 16 -> 0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (astC36_post L wsG hsG lbG s T mcp1 n1 nextlen curlen cnt (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) sp gp tp F fc m0)
      (MS (astR L T mcp1 (G_BV L) x5 x6 (G_BB L) (wz nextlen) (wz n1) x12 x16 x17 x19 x22 (G_PD L) (G_PB L)
               x26 (wz curlen) x28 (wz cnt) x31 sp gp tp) F (wz ST_C36) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EV El EMH HBB MI MU WM AM FRS SPs SPb SPH RDB RV Rl RBV RPD ROOM. unfold astR, ST_C36.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  apply (rw_cells_transport asegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
  open_EM EMH.
  destruct (RDB m MU WM MI 16 ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  clear EV El.
  zstep.
  ck3. sl. zstep. zstep. zs. rewrite (zx16_small l) by lia. sl.
  ck3. zs2. sl.
  zstep. zstep. zs. rewrite (zx16_small V) by lia. sl.
  zs. zs. zs2. zs.
  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs.
  zstep. br_cases K.
  -
    zs2. zstep. sl. zs.
    reg_as (BV + l) (BV + l).
    apply evt_done. unfold astC36_post, astR, ST_X36, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. zstep. sl. zstep. zstep. sl. zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zs2. zs.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. zs.
    reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold astC36_post, astR, ST_X36, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Lemma astX36 : forall (s : deflate_state) (T mcp1 n1 nextlen curlen cnt : Z) (PB : arr) (PD BB BV : Z) (w : word) (m0 : mem)
    (x5 x6 x7 x16 x19 x22 x26 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD w (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m0 (bv_unsigned sp + 8) (ast_slots L) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 4 * lbG <= bv_unsigned sp -> bv_unsigned sp + 160 <= 2^47 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - 2 < BV -> PD + 2 <= 4 * lbG) -> 3 <= cnt < 32768 ->
  evt asegs (astT_post L wsG hsG lbG s T mcp1 n1 nextlen curlen (sbF_PB PB PD BB BV (cnt - 3) 2) (sbF_PD PD BV 2) (sbF_BB BB BV (cnt - 3) 2) (sbF_BV BV 2) sp gp tp F fc m0)
      (MS (astR L T mcp1 (G_BV L) x5 x6 x7 (wz nextlen) (wz n1) (wz BV) x16 (H_BB L) x19 x22 (G_PD L) (G_PB L)
               x26 (wz curlen) (H_BV L) (wz cnt) x31 sp gp tp) F (wz ST_X36) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HW MI MU WM AM FRS SPs SPb SPH RBV RPD ROOM Rcnt. unfold astR, ST_X36.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  apply (rw_cells_transport asegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
  open_EM EMH.
  zstep. zstep. zstep. zs2. zstep.
  zstep. br_cases K.
  -
    zstep. sl. zs. zs.
    sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW). rewrite (nbv_eqm BB BV (cnt - 3) (65535 + cnt + -2) (cnt36_eqm cnt)) in LO.
    zs. zstep. zstep.
    zstep. zstep. sl. zs.
    apply evt_done. unfold astT_post, astR, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 2) BV)) by lia. do 17 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. sl. zs. zs.
    sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW). rewrite (nbv_eqm BB BV (cnt - 3) (65535 + cnt + -2) (cnt36_eqm cnt)) in LO.
    zs.
    zstep. zstep. sl. zstep. zstep. sl. zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (cnt - 3)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (cnt - 3)) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (cnt - 3))) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep.
    zs2. replace (65535 + cnt + -2) with (65535 + (cnt - 3 + 3) + -2) by lia. rewrite (land16_x (cnt - 3)) by lia.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (cnt - 3) (16 - BV) ltac:(lia)) as RSH.
    zs. zstep. zstep.
    zstep. zstep. sl. zs.
    reg_as (BV + -14) (BV + 2 - 16).
    apply evt_done. unfold astT_post, astR, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 2) BV)) by lia. do 17 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Lemma astR36 : forall (s : deflate_state) (bfc bdl : arr) (T mcp1 n1 nextlen curlen cnt V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x5 x6 x12 x16 x17 x19 x22 x26 x28 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get bfc 16 -> l = arr_get bdl 16 ->
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m0 (bv_unsigned sp + 8) (ast_slots L) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 4 * lbG <= bv_unsigned sp -> bv_unsigned sp + 160 <= 2^47 ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 65536 -> 0 <= BV <= 16 -> 0 <= PD -> 3 <= cnt < 32768 ->
  sbs_ok (4 * lbG) (upd4 s PB PD BB BV) [(V, l); (cnt - 3, 2)] ->
  evt asegs (astT_post L wsG hsG lbG s T mcp1 n1 nextlen curlen
               (sbF_PB (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) (cnt - 3) 2) (sbF_PD (sbF_PD PD BV l) (sbF_BV BV l) 2)
               (sbF_BB (sbF_BB BB BV V l) (sbF_BV BV l) (cnt - 3) 2) (sbF_BV (sbF_BV BV l) 2) sp gp tp F fc m0)
      (MS (astR L T mcp1 (G_BV L) x5 x6 (G_BB L) (wz nextlen) (wz n1) x12 x16 x17 x19 x22 (G_PD L) (G_PB L)
               x26 (wz curlen) x28 (wz cnt) x31 sp gp tp) F (wz ST_C36) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EV El EMH HBB MI MU WM AM FRS SPs SPb SPH RDB RV RBV RPD Rcnt HSB.
  apply sbs_ok_cons_flat in HSB. destruct HSB as (Rl & ROOM & HSB2). apply sbs_ok_cons_flat in HSB2. destruct HSB2 as (_ & ROOM2 & _).
  pose proof (sbF_BV_range BV l RBV Rl) as RBV1. pose proof (sbF_PD_range PD BV l RPD) as RPD1.
  callA (astC36 s bfc bdl T mcp1 n1 nextlen curlen cnt V l PB PD BB BV wbb m0).
  1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
  1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. } 1:{ exact RV. } 1:{ exact Rl. }
  1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
  clear MU WM MI EMH HBB.
  eapply (astX36 s T mcp1 n1 nextlen curlen cnt); try eassumption; lia.
Qed.
End STC.
Arguments astC36_post : clear implicits.
