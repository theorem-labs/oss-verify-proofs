(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Z_trbtA21.v md5                                 ; global table               (0 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA21.v md5                                  *)
(* w5a-carry (            ): A/Z_trbtA21.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta ad391313fb6cace4c0c877f8306eb182 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA13.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA18.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA19.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA20.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.

Local Notation wz := (Z_to_bv 64).

Definition BT_FLAG : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1994)%Z).
Definition BT_EPI : Z := (symaddr (Symbols.Asan.s_build_tree + 0x19d0)%Z).

Section REL.
Variable L : dlay.
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.

Lemma btA_rel1 : forall (T Fr dsc mc v128 : Z) (js : list byte) (h1 h2 : word) (w16 w24 w32 : word) (j160 : list byte)
    (x1 x5 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m (Z.shiftr Fr 3 + SHB) (btF_sh1 js) -> rw_cells asegs m Fr [C8 (wz 0x41b58ab3); C8 h1; C8 h2] ->
  rw_cells asegs m (bv_unsigned x9 + 16) (btB_slots L Fr dsc mc v128 w16 w24 w32 j160) -> mem_inv asegs m ->
  0x5fc000 <= Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x1a80)%Z) <= Z.shiftr Fr 3 + SHB -> (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 -> 0 < dl_As L ->
  evt asegs (fun ms' => exists x10' m',
      ms' = MS (mkR x1 x9 gp tp x5 (wz (Z.shiftr Fr 3 + SHB)) (wz (Fr + 32)) x8 x9 x10' (wz Fr) x12 x13 x14 x15 x16 x17 (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 2976)) x25 (wz SHB) (wz Fr) x28 x29 x30 x31)
               F (wz BT_FLAG) fc None m' (seg_rom asegs)
      /\ munch [(Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (Fr, Fr + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (bv_unsigned x9 + 16) (btB_slots L Fr dsc mc v128 w16 w24 w32 j160))
    (MS (mkR x1 x9 gp tp x5 (wz (Z.shiftr Fr 3 + SHB)) (wz (Fr + 32)) x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 2976)) x25 (wz SHB) (wz Fr) x28 x29 x30 x31)
        F (wz GC_EXIT) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros SHF HDR SL MI F0 F64 FH SH0 SEPfs SP9 SPH SEPf9 SEPs9 Rs0.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (Fr, Fr + 8)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold btF_sh1 in SHF. unfold btB_slots in SL. unfold GC_EXIT.
  zhide.
  zstep. sbz. sbz. sbz. sbz.
  zstep. zs2. zs.
  zstep. zstep. br_cases K; [exfalso; lia|].
  zstep. remember (Z.shiftr Fr 3 + SHB) as SF eqn:ESF. do 16 sbz. subst SF.
  apply evt_done. unfold BT_FLAG. do 2 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact SL].
Qed.

Lemma btA_rel2 : forall (fl : Z) (x : byte) (T Fr : Z)
    (x1 x5 x8 x9 x10 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  ro_cells asegs m (Fr + 120) [C8 (wz fl)] -> rw_cells asegs m fl [C1 x] -> mem_inv asegs m -> 0 < fl < 2^47 -> 0x5fc000 <= Fr -> Fr + 128 < 2^47 ->
  evt asegs (fun ms' => exists m',
      ms' = MS (mkR x1 x9 gp tp x5 (wz (Z.shiftr Fr 3 + SHB)) (wz (Fr + 32)) x8 x9 (wz fl) (wz Fr) x12 x13 x14 x15 x16 x17 (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 2976)) x25 (wz SHB) (wz Fr) x28 x29 x30 x31)
               F (wz BT_EPI) fc None m' (seg_rom asegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' fl [C1 (Z_to_bv 8 0)])
    (MS (mkR x1 x9 gp tp x5 (wz (Z.shiftr Fr 3 + SHB)) (wz (Fr + 32)) x8 x9 x10 (wz Fr) x12 x13 x14 x15 x16 x17 (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 2976)) x25 (wz SHB) (wz Fr) x28 x29 x30 x31)
        F (wz BT_FLAG) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FLP FLC MI FL0 F0 FH.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold BT_FLAG.
  zhide.
  zstep. sbz. zstep.
  apply evt_done. unfold BT_EPI. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma btA_epi : forall (usp : Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (x1 x2 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m (usp + -104) (btA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> mem_inv asegs m -> 304 <= usp -> usp < 2^63 ->
  evt asegs (fun ms' => ret_stF ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x10 m ms')
    (MS (mkR x1 x2 gp tp x5 x6 x7 (wz usp) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz BT_EPI) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros SAV MI U0 UH. unfold btA_saved in SAV. unfold BT_EPI.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  zstep. do 13 zstep. zstep. zstep.
  apply evt_done. unfold ret_stF. do 16 eexists. reflexivity.
Qed.
End REL.
