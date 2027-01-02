(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SU_A48_proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AD_diag.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12: use linked contracts for gzip queries. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts ZHooksS GzPrintf_m GzCompFrame GzGrowS GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSExitErrnoP ZliftSRefileP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzBoundS_proof AstrOk GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv PA_zsite U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS GzRepsC GzCallConcU GzPrintfSUw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepGrant_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2 zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require cstr_siteG_SU cstr_siteG_SU_proof U_u16_SU U_u16_SU_proof RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_proof SU_A11_lib SU_A35_proof SU_A47_lib GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzInHeapS GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzBoundS GzWriteRun GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRheapLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintfRun GzPrintfRunPf GzPrintfPieces48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzVprintfSU Stdio_kit2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSUf GzRefileMachSU MinvcAstrSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A48_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

 
Module U32S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.
Module A26S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.
Module H16S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.
Module RMIP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.
Module GRC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.
Module FMSU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_memset.

 
Lemma rw_cells_CB1_C1 : forall segs (m : word -> option byte) A b, rw_cells segs m A [CB 1 [b]] -> rw_cells segs m A [C1 b].
Proof. intros segs m A b [[Hwf Hb] Hw]. split; [split|]; cbn in *; tauto. Qed.

 
Lemma astr_byte0 : forall segs (m : word -> option byte) A (sa : list byte),
  rw_cells segs m A [CB 40001 sa] -> exists b0, rw_cells segs m A [C1 b0] /\ exists rest, sa = b0 :: rest.
Proof.
  intros segs m A sa H.
  pose proof (rw_cells_split_CB segs m A [] 40001 sa [] [1%nat; 40000%nat] H eq_refl) as H2. cbn [app mk_CB_cells] in H2.
  destruct (proj1 (Startup_kit.rw_cells_app segs m A [_] _) H2) as [H3 _].
  destruct sa as [|b sa'].
  - exfalso. destruct H as [[Hwf _] _]. destruct Hwf as [Hl _]. discriminate Hl.
  - exists b. split; [apply rw_cells_CB1_C1; exact H3| exists sa'; reflexivity].
Qed.

 
Lemma rw_cells_CB_join1 : forall segs (m : word -> option byte) A (n : nat) (x : list byte) b,
  rw_cells segs m A [CB n x] -> rw_cells segs m (A + Z.of_nat n) [C1 b] -> rw_cells segs m A [CB (S n) (x ++ [b])].
Proof.
  intros segs m A n x b H1 H2.
  assert (H : rw_cells segs m A ([CB n x] ++ [C1 b])).
  { apply (proj2 (Startup_kit.rw_cells_app segs m A _ _)). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  destruct H as [[Hwf Hb] Hw]. destruct H1 as [[Hwf1 _] _]. destruct Hwf1 as [Hl1 _].
  split; [split|].
  - split; [| exact I]. cbn [cell_wf]. rewrite length_app. cbn [length]. rewrite Hl1. lia.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite ?app_nil_r in *. rewrite <- ?app_assoc in *. cbn [app] in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. rewrite Nat.add_0_r. replace (S n) with (n + 1)%nat by lia. exact Hw.
Qed.

Lemma S48_ENTRY_arm : SU_ARM_ENTRY 48 = S48_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma mf_sd_pc48 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc48 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc48 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc48; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma sd_pc_h48 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma cells_size_map_C8_48 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Lemma ro_bytes_b_rom48 : forall segs (bs : list byte) A, ro_bytes_b segs A bs = true ->
  forall i, 0 <= i < Z.of_nat (length bs) -> seg_rom segs (Mem.wa (A + i)) <> None.
Proof.
  intros segs bs. induction bs as [|b bs IH]; intros A H i Hi; cbn [length] in Hi; [lia|].
  cbn [ro_bytes_b] in H. destruct (seg_rom segs (Mem.wa A)) as [b'|] eqn:E; [|discriminate H].
  apply andb_prop in H as [_ H].
  destruct (Z.eq_dec i 0) as [->|NZ].
  - rewrite Z.add_0_r, E. discriminate.
  - replace (A + i) with (A + 1 + (i - 1)) by lia. apply (IH (A + 1) H). lia.
Qed.

 
Lemma stall_ro48 : forall x,
  GzVprintfSU.STALL_A_U <= x < GzVprintfSU.STALL_A_U + (Prelim.zlength GzPrintf_m.STALL_MSG + 1) ->
  ro_addr psegsUS (wz x) = true.
Proof.
  intros x Hx.
  assert (H : forallb (fun i => ro_addr psegsUS (wz (GzVprintfSU.STALL_A_U + Z.of_nat i)))
                (seq 0 (Z.to_nat (Prelim.zlength GzPrintf_m.STALL_MSG + 1))) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat (x - GzVprintfSU.STALL_A_U))).
  rewrite Z2Nat.id in H by lia.
  replace (GzVprintfSU.STALL_A_U + (x - GzVprintfSU.STALL_A_U)) with x in H by lia.
  apply H. apply in_seq. lia.
Qed.

Lemma forallb_byte48 : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof.
  induction l as [|c l IH]; intros H; [apply Forall_nil|]. cbn [forallb] in H. apply andb_prop in H. destruct H as [H1 H2].
  apply andb_prop in H1. destruct H1 as [Ha Hb]. apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  apply Forall_cons; [lia | apply IH; exact H2].
Qed.

 
Lemma fmt_ro48 : forall k : N, (k < 9)%N ->
  ro_bytes_b psegsUS (S48_FMT (Z.of_N k)) (F_fmt_fp_lib.zb (GzPrintfArmS.pf_fmt k)) = true
  /\ Printf_model2.pass1_ok2 (GzPrintfArmS.pf_fmt k) = true
  /\ 65536 <= S48_FMT (Z.of_N k)
  /\ S48_FMT (Z.of_N k) + Prelim.zlength (GzPrintfArmS.pf_fmt k) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT
  /\ S48_FMT (Z.of_N k) + Prelim.zlength (GzPrintfArmS.pf_fmt k) <= 1683456
  /\ Forall (fun c => 0 <= c < 256) (GzPrintfArmS.pf_fmt k).
Proof.
  intros k Hk.
  assert (K : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
  destruct K as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
    (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]);
    (split; [apply Z.leb_le; vm_compute; reflexivity|]); (split; [apply Z.leb_le; vm_compute; reflexivity|]);
    (split; [apply Z.leb_le; vm_compute; reflexivity|]);
    apply forallb_byte48; vm_compute; reflexivity.
Qed.

 
Lemma mod64_mod32_48 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma s32_sx32_48 : forall x, s32 x = GzPrintfArmS.sx32 x.
Proof.
  intros x. unfold s32, GzPrintfArmS.sx32.
  destruct (Z.ltb_spec x (2^31)); destruct (Z.leb_spec 2147483648 x); first [reflexivity | lia].
Qed.
Lemma sx32_range48 : forall x, 0 <= x < 2^32 -> -2^31 <= GzPrintfArmS.sx32 x < 2^31.
Proof. intros x H. unfold GzPrintfArmS.sx32. destruct (Z.leb_spec 2147483648 x); lia. Qed.
Lemma slot_s32_48 : forall x, bv_unsigned (Z_to_bv 64 (s32 x)) mod 2^32 = GzPrintfArmS.sx32 x mod 2^32.
Proof. intros x. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32_48, s32_sx32_48. reflexivity. Qed.
Lemma slot_s32u_48 : forall x, 0 <= x < 2^32 -> bv_unsigned (Z_to_bv 64 (s32 x)) mod 2^32 = x.
Proof.
  intros x H. rewrite slot_s32_48. unfold GzPrintfArmS.sx32. destruct (Z.leb_spec 2147483648 x).
  - replace (x - 4294967296) with (x + (-1) * 2^32) by lia. rewrite Z.mod_add by lia. apply Z.mod_small; lia.
  - apply Z.mod_small; lia.
Qed.
Lemma slot_s32li_48 : forall x, bv_unsigned (Z_to_bv 64 (s32 x)) = GzPrintfArmS.sx32 x mod 2^64.
Proof. intros x. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite s32_sx32_48. reflexivity. Qed.
Lemma slot_small48 : forall v, 0 <= v < 2^31 -> -2^31 <= v < 2^31 /\ bv_unsigned (Z_to_bv 64 v) mod 2^32 = v mod 2^32.
Proof. intros v H. split; [lia|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_48. Qed.
Lemma byte1_48 : forall x, 0 <= x -> Z.land (Z.shiftr x 8) 255 = (x / 256) mod 256.
Proof. intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256. apply land255_mod. apply Z.div_pos; lia. Qed.
 
Lemma mrd_present48 : forall (m : word -> option byte) a, seg_rom psegsUS (Mem.wa a) <> None ->
  exists b, Mem.mrd psegsUS m (Mem.wa a) = Some b.
Proof.
  intros m a H. unfold Mem.mrd. destruct (m (Mem.wa a)) as [b|]; [exists b; reflexivity|].
  destruct (seg_rom psegsUS (Mem.wa a)) as [b|] eqn:E; [exists b; reflexivity| contradiction].
Qed.

 
Lemma astr_slack_present48 : forall (m : word -> option byte) a,
  AddrUS.d_sc_astr + 40001 <= a < AddrUS.d_sc_astr + 40001 + 6 -> exists b, Mem.mrd psegsUS m (Mem.wa a) = Some b.
Proof.
  intros m a Ha. apply mrd_present48.
  assert (H : forallb (fun i => match seg_rom psegsUS (Mem.wa (AddrUS.d_sc_astr + 40001 + Z.of_nat i)) with
                                | Some _ => true | None => false end) (seq 0 6) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat (a - (AddrUS.d_sc_astr + 40001))) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia.
  replace (AddrUS.d_sc_astr + 40001 + (a - (AddrUS.d_sc_astr + 40001))) with a in H by lia.
  destruct (seg_rom psegsUS (Mem.wa a)); [discriminate | discriminate H].
Qed.

 
Lemma astr_apart48 :
  65536 <= AddrUS.d_sc_astr /\ AddrUS.d_sc_astr + 40007 <= 1683456
  /\ AddrUS.seg2_lo <= AddrUS.d_sc_astr /\ AddrUS.d_sc_astr + 40001 <= AddrUS.img_hi
  /\ AddrUS.d_sc_astr + 40001 <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent
  /\ AddrUS.d_sc_astr + 40001 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP - 164
  /\ AddrUS.d_sc_astr + 40001 <= DUSImg.PAEF_BLOCK /\ AddrUS.d_sc_astr + 40001 <= DUSImg.PAEF_EXT
  /\ AddrUS.d_sc_astr + 40001 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC
  /\ AddrUS.d_sc_astr + 40001 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO
  /\ AddrUS.d_sc_astr + 40001 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP + 8 <= AddrUS.d_sc_astr
  /\ AddrUS.d_sc_astr + 40001 + 6 <= 2^47 /\ (- (AddrUS.d_sc_astr + 40000 + 1)) mod 8 = 6.
Proof.
  repeat (split; [first [ (apply Z.leb_le; vm_compute; reflexivity) | (vm_compute; reflexivity) ] |]).
  vm_compute. reflexivity.
Qed.

 
Ltac far48 Hx R :=
  lazymatch type of R with
  | ?L <= _ < ?H =>
      let LB := fresh "LB48" in
      first [ (assert (LB : AddrUS.d_sc_astr + 40007 <= L) by (apply Z.leb_le; vm_compute; reflexivity))
            | (assert (LB : H <= AddrUS.d_sc_astr) by (apply Z.leb_le; vm_compute; reflexivity)) ];
      clear - Hx R LB; lia
  end.

Lemma nodup_flat_map_in48 : forall {A B} (f : A -> list B) (l : list A) x, List.NoDup (flat_map f l) -> In x l ->
  List.NoDup (f x).
Proof.
  intros A B f l x. induction l as [|a l IH]; intros ND Hin; [destruct Hin|]. cbn in ND.
  destruct Hin as [<-|H]; [exact (NoDup_app_remove_r _ _ ND)| exact (IH (NoDup_app_remove_l _ _ ND) H)].
Qed.



Ltac if48 H := match type of H with context [if ?b then _ else _] => destruct b end.
Lemma gzv_res48 : forall {G : Type} (hk : ZHooksS.gzhooks G) g0 out r0 s p s',
  GzPrintf_m.gzvprintf_x hk g0 out r0 s = Prog.MRet (p, s') ->
  fst p = GzStateS.gz_err (snd p) \/ fst p = 0 \/ fst p = GzPrintf_m.Z_STREAM_ERROR \/ fst p = r0.
Proof.
  intros G hk g0 out r0 s p s' H. unfold GzPrintf_m.gzvprintf_x in H.
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; right; right; left; reflexivity|].
  apply GzCompFrame.sbind_ret in H as (g1 & s1 & _ & H). cbv beta in H.
  apply GzCompFrame.sbind_ret in H as ([ri g2] & s2 & _ & H). cbv beta iota in H.
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; left; reflexivity|].
  apply GzCompFrame.sbind_ret in H as ([rz g3] & s3 & _ & H). cbv beta iota in H.
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; left; reflexivity|].
  apply GzCompFrame.sbind_ret in H as ([v g4] & s4 & _ & H). cbv beta iota zeta in H.
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; left; reflexivity|].
  if48 H.
  { unfold GzPrintf_m.gzv_stall in H. apply GzCompFrame.sbind_ret in H as (g5 & s5 & _ & H).
    apply GzCompFrame.sret_ret in H as (E & _). subst p. left; reflexivity. }
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; right; left; reflexivity|].
  unfold GzPrintf_m.gzv_tail in H. apply GzCompFrame.sbind_ret in H as ([v2 g6] & s6 & _ & H). cbv beta iota zeta in H.
  if48 H.
  - if48 H.
    + unfold GzPrintf_m.gzv_stall in H. apply GzCompFrame.sbind_ret in H as (g7 & s7 & _ & H).
      apply GzCompFrame.sret_ret in H as (E & _). subst p. left; reflexivity.
    + apply GzCompFrame.sret_ret in H as (E & _). subst p. left; reflexivity.
  - if48 H; apply GzCompFrame.sret_ret in H as (E & _); subst p; [left; reflexivity | right; right; right; reflexivity].
Qed.

Lemma half1_48 : forall x, 0 <= x < 2^32 -> Z.land (Z.shiftr x 16) 65535 = x / 65536.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536. change 65535 with (Z.ones 16).
  rewrite Z.land_ones by lia. apply Z.mod_small. split; [apply Z.div_pos; lia|].
  change (2^16) with 65536. apply Z.div_lt_upper_bound; lia.
Qed.

 
Lemma sum_astr48 : sum_nat [40000%nat; 1%nat] = 40001%nat.
Proof. reflexivity. Qed.
Lemma z2n_40000_48 : Z.to_nat 40000 = 40000%nat.
Proof. reflexivity. Qed.
Lemma n2z_40000_48 : Z.of_nat 40000 = 40000.
Proof. reflexivity. Qed.
Lemma n2z_40001_48 : Z.of_nat (40000 + 1) = 40001.
Proof. reflexivity. Qed.
Lemma cs_40000_48 : forall (l : list byte), Z.of_nat (cells_size [CB 40000 l]) = 40000.
Proof. intros l. reflexivity. Qed.

 
Section Sim48.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  Lemma u16_two_u8_48 : forall c P,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c P = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val c P + 256 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) P
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c P = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)).
  Proof.
    intros c P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_fun.
    rewrite !(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u8_val_obyte _ P), !(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.u8_pc_obyte _ P). vmcbn.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
  Qed.
  Lemma u16_sim48 : forall (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D d)) (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D d)).
  Proof.
    intros d c R WF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1). destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d) as [a d1]. cbn [fst snd] in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2). destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8_48 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|]. split; [| split; [exact W2| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K1| exact K2]]].
    rewrite EP. exact R2.
  Qed.
End Sim48.

 
Lemma pad8_le48 : forall y T, y <= T -> T mod 8 = 0 -> y + (- y) mod 8 <= T.
Proof. intros y T H HT. Z.div_mod_to_equations. lia. Qed.
Lemma mod16_mod8_48 : forall x, x mod 16 = 0 -> x mod 8 = 0.
Proof. intros x H. Z.div_mod_to_equations. lia. Qed.

Section SU48.
  Context {rc : runConstT}.
   
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
  Hypothesis Z48S : zstepS 48%N = GzPrintfArmS.op_gz_printf raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK48S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 48%N.
  Hypothesis BKK48S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 48%N.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
   
  Hypothesis GZPRINTF : forall F LA, @GzPrintfSUw.gzprintf_stmtU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU (GzCallConcU.gzc_str_outU F LA) GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GzCallConcU.gzc_rclientU GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC.
  Hypothesis LOC_U : forall F (m m' : mem), ExitKitUS.exit_kitSU m -> presSU F (winArmSU F) m m' ->
    GzLocaleP.LOCALE_OK psegsUS m' (Z_to_bv 64 RATP).

  Lemma presSU_monoG48 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

   
  Lemma presSU_of_munchG48 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof using.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

   
  Lemma presSU_astr48 : forall F (W : Z -> Prop) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ (SU_SC_ASTR <= a < SU_SC_ASTR + 40001)) ->
    SU_SC_ASTR + 40001 <= ac_sp F - SU_DS_FRAME ->
    munch [(SU_SC_ASTR, SU_SC_ASTR + 40001)] m m' -> wmono psegsUS m m' -> presSU F W m m'.
  Proof using.
    intros F W m m' KB SPA MU WM a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    cbn [outside]. split; [| exact I]. intros [X1 X2].
    unfold pclientSU in HC. destruct HC as [[H1 _]|[(b & Hb & Hr)|[H1 H2]]].
    - lia.
    - exact (KB b a Hb Hr (conj X1 X2)).
    - apply H2. unfold plib_wSU. left. unfold PLIB_W_LO, PLIB_W_HI, SU_SC_ASTR in *. lia.
  Qed.

  

  Lemma u16_stepSU48 : forall {B : Type} (k : Z -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
      (F : actxSU) (d : DS) st (m : mem) c (Q : B * DS -> PState -> machine_state -> Prop)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c -> dinv d -> d_pc d <= d_fe d ->
    (forall (m' : mem) (y1 y11 y12 y13 y14 y15 : word),
       MemInvSUc librep hp F (snd (A26S.u16D d)) st m' (set_pc c (H16S.u16_pc c (to_bytes (d_prog d)))) ->
       munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m' ->
       wmono psegsUS m m' ->
       mf 0 d (snd (A26S.u16D d)) -> dinv (snd (A26S.u16D d)) -> 0 <= fst (A26S.u16D d) < 65536 ->
       PA_model.dkeep d (snd (A26S.u16D d)) ->
       implM psegsUS (k (fst (A26S.u16D d)) (snd (A26S.u16D d))) st Q
         (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (A26S.u16D d)))
                  y11 y12 y13 y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD dsl_u16 k d) st Q
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 U_u16_SU.SU_DSL_U16) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM.
    intros B k F d st m c Q x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC DI PC K.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AXF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB & INB & PKC).
    pose proof (PA_lib.u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegsUS m (mv_prog c) P) by (rewrite E1; exact PAY).
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL STH].
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F) by (clear - E1 E2 PTOP ALO; unfold zlength in *; lia).
    pose proof (u16_sim48 hp (ac_pay F) (ac_cfg F) d c REL WF) as (UV & REL' & WF' & K').
    eapply (PA_lib.implMD_run_bind _ A26S.u16D); [intros st0; apply A26S.dsl_u16_run|].
    apply PA_fr_lib.implM_prefix'.
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_u16_SU_proof (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c P (ac_lo F) m);
        [exact V| exact PB| exact MEMI| exact PRE| exact STL| unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME, SU_V_OFF in *; lia| exact PLO]. }
    cbv beta. intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & STL3).
    first [ rewrite <- UV | rewrite UV ].
    set (c3 := set_pc c (H16S.u16_pc c P)) in *.
    set (d3 := snd (A26S.u16D d)) in *.
    assert (MD3 : mf 0 d d3 /\ dinv d3).
    { unfold d3, A26S.u16D. pose proof (PA_model.u8D_prstep d) as S1. destruct (A26S.u8D d) as [ub1 ue1]. cbn [snd] in S1.
      pose proof (PA_model.prstep_mf _ _ S1 PC) as M1. pose proof (PA_model.prstep_dinv _ _ S1 PC DI) as D1.
      assert (PE1 : d_pc ue1 <= d_fe ue1) by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
      pose proof (PA_model.u8D_prstep ue1) as S2. destruct (A26S.u8D ue1) as [ub2 ue2]. cbn [snd] in S2 |- *.
      split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact M1| exact (PA_model.prstep_mf _ _ S2 PE1)| lia| lia]|].
      exact (PA_model.prstep_dinv _ _ S2 PE1 D1). }
    destruct MD3 as [MF3 DI3].
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STL3| eapply stk_transport_disjoint; [exact STH| exact MU3| exact WM3| cbn; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia]).
    assert (DST3 : d_steps d3 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame 0 d d3 MF3 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof K' as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC3 : MemInvSUc librep hp F d3 st m3 c3).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d3 st m m3 _ c c3 AOK MC MU3 WM3);
        try first [exact MI3| exact ST3| exact V3| exact REL'| exact WF'| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST3| exact (Z.eq_le_incl _ _ (eq_sym DST3))| reflexivity].
      unfold PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
    assert (U16R : 0 <= fst (A26S.u16D d) < 65536).
    { pose proof (SU_A11_lib.u16_simS hp (ac_pay F) (ac_cfg F) d c REL WF) as (UV2 & _). rewrite <- UV2. apply SU_A11_lib.u16_valS. }
    apply evt_done.
    exact (K m3 z1 z11 z12 z13 z14 z15 MC3 MU3 WM3 MF3 DI3 U16R K').
  Qed.

  

  Lemma call48_body :
    forall (F : actxSU),
    forall (d : DS),
    forall (t0 a0 a5 s4 : word),
    forall (sv : list word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : @suactx_ok rc F),
    forall (c : vmc),
    forall (LSV : @length word sv = 13%nat),
    forall (FRM : frm0 fc),
    forall (GR1 : 1 <= @d_steps bptr zt zobj d),
    forall (XK : ExitKitUS.exit_kitSU m),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : @ATOP rc <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME),
    forall (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F),
    forall (AB48 : ac_ab F <= 2 ^ 47),
    forall (slot : N),
    forall (e : handle zobj),
    forall (y1 y11 y12 y13 y14 y15 : word),
    let d2 : DS := @sd_pc bptr zt zobj d (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d) in
    let c2 : vmc := set_pc c (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d) in
    let pv : Z := @nthN Z slot (pws c) 0 in
    forall (A0R : 0 <= pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (EE : e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)),
    forall (HK : @h_kind zobj e = K_GZ),
    forall (y21 y22 y23 : word),
    let d3 : DS := SU_A37_proof.chd_m d2 in
    let c3 : vmc := set_pc c2 (u8_pc c2) in
    let ub : Z := SU_A37_proof.chb_m d2 in
    let P3 : list byte := to_bytes (@d_prog bptr zt zobj d3) in
    let xv : Z := (SU_A11_lib.u32D d3).1 in
    let d4 : DS := (SU_A11_lib.u32D d3).2 in
    let c4 : vmc := set_pc c3 (U32S.u32_pc c3 P3) in
    forall (bs : list Z),
    forall (st5 : PState),
    let dt : DS := (A26S.takeD 255 d4).2 in
    forall (p : bptr),
    forall (A : Z),
    let dg : DS := @dsl_zalloc_spec_r2.zgrant zt zobj dt p (16 + @zlength Z bs) in
    let c6 : vmc := set_pc (zalloc_siteA_r2.zgrow_c (DU.Sp.H_take.take_vmc c4 (to_bytes (@d_prog bptr zt zobj d4)) (Z.of_N 255)) A (16 + @zlength Z bs)) (H16S.u16_pc (zalloc_siteA_r2.zgrow_c (DU.Sp.H_take.take_vmc c4 (to_bytes (@d_prog bptr zt zobj d4)) (Z.of_N 255)) A (16 + @zlength Z bs)) (to_bytes (@d_prog bptr zt zobj dg))) in
    let d7 : DS := (A26S.u16D dg).2 in
    forall (DI6 : dinv d7),
    let str : list Z := GzPutArmsS.cstr_before_nul bs in
    let Q48 : machine_state → Prop := λ ms' : machine_state, @implM PState psegsUS (Z * DS) (match GzPrintfArmS.gz_of (@Some (N * handle zobj) (slot, e)) with | @Some _ (slot, hn, g) => ' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzPrintf_m.gzprintf_x ZHooksS.zgS hk g (GzPrintfArmS.pf_fmt (if (9 =? 0)%N then 0%N else (Z.to_N ub mod 9)%N)) (GzPrintfArmS.pf_args (if (9 =? 0)%N then 0%N else (Z.to_N ub mod 9)%N) xv str (if GzPrintfArmS.ASTR_MAX <? (A26S.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26S.u16D dg).1)));; @GzPrintfArmS.gz_hstore PState bptr slot K_GZ (ZO_gz g') hn;;; @znote PState bptr ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))))) ++ udecZ (Z.of_N (if (9 =? 0)%N then 0%N else (Z.to_N ub mod 9)%N)) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ udecZ (if GzPrintfArmS.ASTR_MAX <? (A26S.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26S.u16D dg).1) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzPrintfArmS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <=? 0 then DSL_LIBERR else DSL_OK) | @None _ => @ret PState bptr zt zobj Z DSL_SKIP end d7) st5 (@arm_postSU rc librep hp F 48 d m sv (wz (ac_gp F)) (wz RATP)) ms' in
    forall (m' : mem),
    forall (x5 x6 x7 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (MI' : mem_inv psegsUS m'),
    forall (SV' : rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (@map word cell C8 sv)),
    forall (LC' : ∃ lc : list byte, rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 lc]),
    forall (PR' : presSU F (winArmSU F) m m'),
    forall (DH7 : @d_h bptr zt zobj d7 = @d_h bptr zt zobj d),
    forall (EIN : @In (handle zobj) e (@d_h bptr zt zobj d7)),
    forall (g : GzStateS.gzst),
    forall (HPG : @h_p zobj e = @Some zobj (ZO_gz g)),
    forall (HPG7 : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d7) (@h_empty zobj)) = @Some zobj (ZO_gz g)),
    forall (LA8' LBL8 : list block),
    forall (LR8 : librep m' d7 (pws c6) ((p, mv_arena c6, 16 + @zlength Z bs) :: LA8') LBL8),
    forall (MNL8 : @MemInvSUcNL rc hp F d7 st5 m' c6 ((p, mv_arena c6, 16 + @zlength Z bs) :: LA8') LBL8 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d7)))),
    forall (WF8 : @vm_wf zt zobj d7),
    forall (HP8 : @RHEAP rc st5 (ac_lb F ++ ((p, mv_arena c6, 16 + @zlength Z bs) :: LA8') ++ LBL8) m'),
    forall (SYS8 : TrampSysStmtSU.sys_cells m' (zt_sys (@d_t bptr zt zobj d7))),
    let blk0 : block := ((p, A, 16 + @zlength Z bs) : block) in
    forall (HINV8 : GzStateP.gz_handle_inv psegsUS GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC m' (LibBlkMap.bmap (@d_blocks bptr zt zobj d7) LBL8) pv g),
    forall (PTR : 0 < pv ∧ pv mod 8 = 0),
    forall (PERM8 : @Permutation.Permutation N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d7)) (LibInvD.slots_blks (@d_h bptr zt zobj d7))),
    forall (LBLR8 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d7) LBL8),
    forall (ND8 : @List.NoDup N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d7))),
    forall (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d7) LBL8) g ([] ++ LBL8)),
    forall (M7 : mf (0 + 0 + 0 + 0 + 0 + 0) d d7),
    forall (MS7 : @d_steps bptr zt zobj d7 = @d_steps bptr zt zobj d),
    forall (ROOM8 : arm_room d7),
    forall (SPR : ac_lo F + GzPrintfSUw.GZPRINTF_DEPTH_U <= ac_sp F - SU_DS_FRAME),
    forall (SP16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0),
    forall (RUNg : GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g),
    forall (SUM62 : GzBoundS.gz_sum g < 2 ^ 62),
    forall (STRB : @Forall Z (λ v : Z, 0 < v < 256) str),
    forall (BLS : GzWrite_m.byte_list str),
    forall (SR : 0 < A + 16 ∧ A + 16 + Z.of_nat (@length Z str) + 1 <= A + 16 + @zlength Z bs < 2 ^ 64),
    forall (XIN : ∀ a : Z, GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d7) LBL8) pv g a → in_block LBL8 a),
    forall (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzWriteRun.gz_wokw g),
    let wc : Z := if GzPrintfArmS.ASTR_MAX <? (A26S.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26S.u16D dg).1 in
    forall (WCR : 0 <= wc <= 40000),
    forall (XB' : 0 <= xv < 2 ^ 32),
    forall (SLN255 : (@length Z str ≤ 255)%nat),
    forall (can8 : word),
    forall (SSP8 : ssp_cells m' can8),
    forall (STALL8 : str_outSU F (blk0 :: LA8') GzVprintfSU.STALL_A_U (@zlength Z GzPrintf_m.STALL_MSG + 1)),
    forall (k : N) (RA : Z) (rg2 rg3 rg4 rg5 rg6 rg7 : word), (Z.to_N ub mod 9)%N = k -> (k < 9)%N -> bv_unsigned (Z_to_bv 64 RA) mod 2 = 0 -> ret_pc (Z_to_bv 64 RA) = Z_to_bv 64 RA -> (forall (Q : machine_state -> Prop) (m0 : mem) (F0 : bvmap 5 word) (fc0 : bv 32) (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word), evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F0 (Z_to_bv 64 S48_RET_GZP3) fc0 None m0 (seg_rom psegsUS)) -> evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F0 (Z_to_bv 64 RA) fc0 None m0 (seg_rom psegsUS))) -> GzVprintfSU.args_vpU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU m' (GzCallConcU.gzc_bmapU (d_blocks d7) LBL8) pv g ((ac_lb F ++ blk0 :: LA8') ++ LBL8) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz RATP) [rg2; rg3; rg4; rg5; rg6; rg7] (GzPrintfArmS.pf_args k xv str wc) -> Printf_ref2s.star_args_ok (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k xv str wc) -> Forall (fun a => match a with Printf_model.PA_g _ => False | _ => True end) (GzPrintfArmS.pf_args k xv str wc) -> evt psegsUS Q48 (MS (mkR (Z_to_bv 64 RA) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (Z.of_N k)) (wz pv) (Z_to_bv 64 (S48_FMT (Z.of_N k))) rg2 rg3 rg4 rg5 rg6 rg7 (wz pv) (Z_to_bv 64 wc) (Z_to_bv 64 xv) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 ub) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 AddrUS.f_gzprintf) fc None m' (seg_rom psegsUS)).
  Proof.
    intros F d t0 a0 a5 s4 sv FR fc m AOK c LSV FRM GR1 XK A16 ALO ARS ATR AB48 slot e y1 y11 y12 y13 y14 y15 d2 c2 pv A0R SL EE HK y21 y22 y23 d3 c3 ub P3 xv d4 c4 bs st5 dt p A dg c6 d7 DI6 str Q48 m' x5 x6 x7 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI' SV' LC' PR' DH7 EIN g HPG HPG7 LA8' LBL8 LR8 MNL8 WF8 HP8 SYS8 blk0 HINV8 PTR PERM8 LBLR8 ND8 GIH M7 MS7 ROOM8 SPR SP16 RUNg SUM62 STRB BLS SR XIN WOKW wc WCR XB' SLN255 can8 SSP8 STALL8.
    intros k RA rg2 rg3 rg4 rg5 rg6 rg7 FK KR RAE RPC RAW AVP STAR NOG.
      unfold Q48. apply evt_done.
      cbn [GzPrintfArmS.gz_of]. rewrite HPG. cbv iota zeta.
      change ((9 =? 0)%N) with false. cbv iota. rewrite FK. fold wc.
      destruct (GzPrintfPieces48.pf48_pieces2_some k xv str wc KR XB' STRB SLN255 WCR) as (ps & r0 & EPS & R0B).
      pose proof (GzPrintfRunPf.pr_runP g k xv str wc WOKW BLS) as RUNL.
      pose proof (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ RUNL) as RUNS.
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYS8) as SWF8.
      destruct (RUNS (ZHooksS.gs0 d7) eq_refl SWF8) as (a0' & gh' & EQR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
      destruct (fmt_ro48 k KR) as (ROB & P1 & FLO & FHI & FHI2 & FBY).
      assert (AH8 : GzWriteS.gz_ahandle psegsUS LibBlkMap.bmap GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC
                      m' d7 LBL8 pv g).
      { unfold GzWriteS.gz_ahandle. split; [| exact GIH].
        pose proof HINV8 as H8. unfold GRC.gz_whinvC in H8. exact H8. }
      assert (FBA : bytes_at psegsUS m' (S48_FMT (Z.of_N k)) (F_fmt_fp_lib.zb (GzPrintfArmS.pf_fmt k))).
      { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Stdio_kit2.fmt_bytes_at;
          [exact MI' | exact ROB | clear - FLO; lia | clear - FLO FHI2; lia]. }
      assert (FROM : forall i, 0 <= i < Prelim.zlength (GzPrintfArmS.pf_fmt k) ->
                       seg_rom psegsUS (Mem.wa (S48_FMT (Z.of_N k) + i)) <> None).
      { intros i Hi. apply (ro_bytes_b_rom48 _ _ _ ROB). rewrite F_fmt_fp_lib.zb_length.
        unfold Prelim.zlength in Hi. clear - Hi. lia. }
      assert (FNF : forall x, S48_FMT (Z.of_N k) <= x < S48_FMT (Z.of_N k) + Prelim.zlength (GzPrintfArmS.pf_fmt k) ->
                      ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d7) LBL8) pv g x).
      { intros x Hx FP. apply XIN in FP. destruct FP as (kb & Hk & Hr).
        pose proof (RMIP.RHEAP_block_range_proof _ _ _ _ HP8
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hk))))) as (_ & _ & _ & _ & R5).
        clear - R5 Hr Hx FLO FHI2. lia. }
      assert (POSB : GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + r0 <= GzStateS.GZ_OFF_MAX).
      { unfold GzBoundS.gz_sum in SUM62. clear - SUM62 R0B. unfold GzStateS.GZ_OFF_MAX. lia. }
      assert (LOWG : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> 0 < r0 -> GzBoundS.gz_lowU g).
      { intros _ _. exact (proj1 RUNg). }
       
      assert (TK : 0 <= GzVprintfSU.GZVPRINTF_TICKS_U <= ARM_TICKS_MAX) by (split; apply Z.leb_le; vm_compute; reflexivity).
      assert (DP : 0 <= GzPrintfSUw.GZPRINTF_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
      pose proof RAE as RAU.
      pose proof (GzArmCallSU.minv_gz_call_preU librep hp F d7 st5 m' c6 (blk0 :: LA8') LBL8 (ac_sp F - SU_DS_FRAME)
                    GzPrintfSUw.GZPRINTF_DEPTH_U GzVprintfSU.GZVPRINTF_TICKS_U (Z_to_bv 64 RA) fc AOK MNL8 LR8 LR_BLKS DI6 ROOM8
                    DP SPR ltac:(unfold GzArmCallSU.gzarm_spU; lia) SP16 TK RAU FRM (LOC_U F m m' XK PR')) as CP.
       
      assert (XS48 : forall x, bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) - 48 <= x <
                               bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) ->
                       ~ GzCallP.gz_xsys AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RATP) x).
      { pose proof CP as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _).
        assert (D48 : 48 <= GzPrintfSUw.GZPRINTF_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
        intros x Hx. pose proof (@ATOP_lo rc) as HA0.
        unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
        intros [H|[H|H]].
        - clear - H Hx LOD SAP EAP HATOP HA0 D48. lia.
        - clear - H Hx LOD SAP EAP HATOP HA0 D48. lia.
        - pose proof (GzCallConcU.gzc_sched_belowU _ H) as SB. clear - SB Hx LOD SAP EAP HATOP HA0 D48. lia. }
      eapply implMD_bind.
      { eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno _ _ ZHooksD.G0 _ d7 a0' gh' st5 _ _ EQR).
        eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free _ _ ZHooksD.G0 _ snd _ 16 16 d7 slot g st5 _ _ RUNL).
        - intros a kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
          + exact (proj1 (proj2 (RW WM))).
          + destruct (RN WM) as [-> P]. exact P.
        - exact SWF8.
        - exact HPG7.
        - exact PERM8.
        - exact ND8.
        - exact (proj1 (di_ids _ DI6)).
        - pose proof (vw_alloc_n _ WF8) as AN8. clear - AN8. lia.
        - destruct ROOM8 as (_ & RM82 & _). unfold ARM_TICKS_MAX in RM82. clear - RM82. lia.
        - unfold GzPrintf_m.gzprintf_x. rewrite EPS.
          lazymatch goal with
          | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                          ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
              eapply (GZPRINTF F (blk0 :: LA8') w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21
                        w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 FR fc m' st5 d7 (ac_lb F ++ blk0 :: LA8') LBL8 pv g
                        (ac_lo F) (ac_ab F) (S48_FMT (Z.of_N k)) (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k xv str wc)
                        ps r0)
          end.
          all: first
            [ (apply unsigned_lit; first [ exact A0R | (clear - SR; lia) ])
            | exact (proj1 PTR)
            | (unfold GzHandleSU.gz_ptrU; exact PTR)
            | exact AH8
            | exact CP
            | exact FBA
            | exact FBY
            | exact P1
            | exact FLO
            | exact FHI
            | exact FROM
            | exact FNF
            | exact XS48
            | exact AVP
            | exact EPS
            | exact POSB
            | exact STAR
            | exact NOG
            | exact SSP8
            | exact STALL8
            | exact LOWG
            | reflexivity
            | (match goal with |- ?G => idtac "SU48_GZPRINTF_LEFT" G end;
               match type of SSP8 with ?T => idtac "SSP8_TYPE" T end; fail 1) ]. }
      idtac "SU48_CALL_POST".
       
      cbv beta. intros [r g'] d9 st9 ms9 ((PO9 & RF9) & EA9 & ZX9 & AN9 & SO9 & ZE9).
      cbn [fst snd] in EA9, ZX9, AN9, RF9, ZE9.
      unfold GzVprintfSU.gzv_postU in PO9. cbv beta iota zeta in PO9.
      destruct PO9 as (o9a & o9b & o9c & o9d & o9e & o9f & o9g & o9h & o9i & o9j & o9k & o9l & o9m & o9n & F9 & fc9 & m9 & LBL9
                       & -> & POST9 & BKEEP9 & LKEEP9 & AH9).
      idtac "SU48_POST_FACTS".
      destruct LC' as (lc & LC8).
       
      pose proof POST9 as POST9n. pose proof XIN as XIN9.
       
      pose proof EQR as EQ9. rewrite <- EA9 in EQ9. rewrite <- EA9 in RR.
      assert (EQ9' : GzPrintf_m.gzvprintf_x (ZHooksS.hooksS ZHooksD.G0) g (concat ps) r0 (ZHooksS.gs0 d7)
                       = Prog.MRet ((r, g'), gh')).
      { pose proof EQ9 as E. cbv beta in E. unfold GzPrintf_m.gzprintf_x in E. rewrite EPS in E. exact E. }
      assert (RES9 : r = GzStateS.gz_err g' \/ r = 0 \/ r = GzPrintf_m.Z_STREAM_ERROR \/ r = r0)
        by exact (gzv_res48 _ _ _ _ _ _ _ EQ9').
      assert (MODEg' : GzStateS.gz_mode g' = GzStateS.gz_mode g).
      { destruct RR as (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
        - destruct (RW WM) as (WK' & _). cbn [snd] in WK'. rewrite WM. exact (proj1 (proj1 WK')).
        - destruct (RN WM) as [EG _]. injection EG as _ EG. rewrite EG. reflexivity. }
      assert (NDG : List.NoDup (GzStateS.gz_blks g)).
      { pose proof (Stdlib.Sorting.Permutation.Permutation_NoDup PERM8 ND8) as NDS. unfold LibInvD.slots_blks in NDS.
        pose proof (nodup_flat_map_in48 _ _ e NDS EIN) as X. cbv beta in X. rewrite HPG in X. exact X. }
      assert (GE : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzGrowS.gz_entry g).
      { intros WM. pose proof (WOKW WM) as (WK & WX). split.
        - split; [exact NDG|]. split; [right; split; [exact WM| exact (conj WK WX)]|]. split.
          + intros SZ. pose proof WK as (_ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
            destruct (SZ0 SZ) as (I0 & O0 & _). split; [exact I0| exact O0].
          + exact (proj1 WX).
        - intros RM. exfalso. rewrite WM in RM. unfold GzStateS.GZ_WRITE, GzStateS.GZ_READ in RM.
          first [discriminate RM | lia]. }
      assert (BNDg : GzBoundS.gz_bndU g).
      { split; [exact (proj1 RUNg)|]. unfold GzBoundS.gz_sum in *. clear - SUM62. unfold GzBoundS.GZ_BND. lia. }
      assert (GROW : GzGrowS.grow (Z.max 0 r0) g g').
      { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
        - pose proof (GzPrintfRunPf.gzprintf_grow g (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k xv str wc)
                        (ZHooksS.gs0 d7) (r, g') gh' (GE WM) BNDg
                        (fun _ => proj1 (proj2 (proj2 HINV8) WM)) SWF8 EQ9) as G.
          unfold GzGrowS.gzprintf_bound in G. rewrite EPS in G. exact G.
        - destruct RR as (_ & RN & _). destruct (RN WM) as [EG _]. injection EG as _ EG. subst g'.
          unfold GzGrowS.grow. intros L. split; [exact L| clear; lia]. }
       
      assert (AN79 : d_alloc_n d7 <= d_alloc_n d9 <= d_alloc_n d7 + 16 /\ d_alloc_n d9 < 2^31).
      { rewrite AN9, TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        destruct ROOM8 as (_ & RM82 & _). unfold ARM_TICKS_MAX in RM82.
        pose proof (vw_alloc_n _ WF8) as AN8.
        lazymatch goal with
        | |- context [?TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick ?l) ?t0] =>
            assert (TSM : forall n t, 0 <= t -> t + Z.of_nat n < 2^32 -> TK n t = t + Z.of_nat n)
              by (clear; induction n as [|n IH]; intros t H0 H1; cbn [TK]; [lia|];
                  rewrite IH by lia; rewrite ZliftSRefileP.rf_m32_small by lia; lia)
        end.
        rewrite TSM by (clear - AN8 RM82 NTR; lia). clear - AN8 RM82 NTR; lia. }
      assert (AN9R : 0 <= d_alloc_n d9 < 2^31) by (pose proof (vw_alloc_n _ WF8) as AN8; clear - AN79 AN8; lia).
       
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d7 d9 st5 st9 m' m9 c6 (blk0 :: LA8') LBL8 LBL9 _
                  (ac_sp F - SU_DS_FRAME) fc9 AOK ltac:(unfold GzArmCallSU.gzarm_spU; clear - SPR DP; lia)
                  MNL8 POST9n XIN9 ZX9 AN9R SO9) as (MNL9 & PRS9 & MAG9 & FRM9 & NDB9 & IDS9).
      pose proof MNL9 as (V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & BRK9 & AEF9 & SO9' & PAY9 & CFG9 & B19 & B29 & B39 & ERR9
                          & SOP9 & PRE9 & SYS9 & SB9 & MEMI9 & ST9 & AUX9 & GZB9 & AST9).
      idtac "SU48_POST_MINV".
       
      rewrite RPC.
      unfold GzPrintfArmS.gz_hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (dR := sd_h d9 (set_nthN slot (d_h d9) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
      assert (LOC9 : rw_cells psegsUS m9 (ac_sp F - SU_DS_FRAME) [CB 248 lc]).
      { eapply (DrvAgree.rw_cells_magree psegsUS _ m' m9); [exact MAG9| exact LC8|].
        cbn [cells_size csize]. intros a Ha. lia. }
      destruct AH9 as (HINV9 & GIH9).
      destruct (SU_A37_proof.gzrep_gzerror_cells psegsUS _ _ m9 _ pv g' (proj1 HINV9) ltac:(lia)) as (msg & GEC9).
      assert (MODE9 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { destruct HINV9 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _) & _).
        unfold GzqLeaf.gz_mode_ok. destruct MD as [-> | ->]; [reflexivity| apply orb_true_r]. }
      assert (PHI : pv + 248 <= ac_sp F - SU_DS_FRAME + 128).
      { destruct HINV9 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & BI & _) & _). destruct BI as (kk & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (RMIP.RHEAP_block_range_proof _ _ _ _ HP9
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
        first [ (clear - R1 R2 R3 R4 Ak Sk ALO ARS ATR AB48 A16; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
      idtac "SU48_POST_HANDLE".
       
      apply PA_fr_lib.implM_prefix'.
      apply RAW.
      destruct (SU_A37_proof.locals_C4 psegsUS m9 _ lc LOC9) as (lx & ly & lw & Llx & Lly & SPL9).
      assert (CW9 : rw_cells psegsUS m9 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m9 _ _ 1 1 SPL9) as X. cbn in X. exact X. }
      eapply (ss48_s8 _ (ac_sp F - SU_DS_FRAME) _ _ lw m9 F9 fc9); [exact MEMI9| exact CW9|].
      intros mZ CWZ MUZ WMZ MIZ.
      assert (GECZ : GzqLeaf.gzerror_cells psegsUS mZ pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC9 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MUZ| exact WMZ| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MUZ| exact WMZ| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact C3| exact MUZ| exact WMZ| cbn [disjoint_from cells_size csize]; lia]. }
      pose proof (@ATOP_range rc) as AR'. unfold ATOP_MIN, ATOP_MAX in AR'.
      eapply (InspectUbsan.error _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
                mZ F9 fc9).
      { exact MIZ. }
      { right. split; [exact GECZ| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right.
        split; [first [ (clear - ALO ARS ATR AB48 A16 AR'; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]|].
        split; [first [ (clear - ALO ARS ATR AB48 A16 AR'; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia) | (unfold SU_DS_FRAME, SU_TR_FRAME in *; lia) ]|].
        split; [clear - A16; unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
        split; [exists (Z_to_bv 64 0); exact CWZ| right; first [ (clear - ALO ARS ATR AB48 A16 AR'; lia) | lia ] ]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE9 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - PTR; lia).
        rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS
          by first [ (clear - ALO ARS ATR AB48 A16 AR'; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ].
        cbn in NS. discriminate NS. }
      intros mG e11 e12 e13 STO CEG MUG WMG MIG.
       
      rewrite (ret_pc_even S48_RET_GZERR) by (unfold S48_RET_GZERR; cbn; lia).
      pose proof GECZ as (_ & _ & _ & ERZ & _). unfold GzStateS.gz_s32 in ERZ.
      eapply (ss48_s9 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g')); [exact ERZ| exact MIG| exact CEG|].
      apply evt_done.
      idtac "SU48_POST_NOTE".
      replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MUG by lia.
      assert (MU9G : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m9 mG)
        by (eapply munch_trans; [exact MUZ | exact MUG]).
      assert (WM9G : wmono psegsUS m9 mG) by (eapply wmono_trans; [exact WMZ | exact WMG]).
      pose proof HINV8 as ((pa8 & ma8 & ia8 & oa8 & nx8 & sq8 & jk8 & hw8 & ef8 & rs8 & fn8 & ni8 & no8 & ao8 & pd18 & pd28
                            & zr18 & zr28 & BI8 & _) & _).
      assert (PC7 : d_pc d7 <= d_fe d7) by (destruct ROOM8 as (RP & _); exact RP).
       
      assert (MCIG : MemInvSUc librep hp F dR st9 mG c6).
      { destruct (SU_A37_proof.zlift_exit_fields38 d7 d9 ZX9) as (XH9 & XA9 & XS9 & XT9).
        pose proof RF9 as RF9c. destruct RF9 as (FR6 & nb & FINC & DB9 & DH9r & PERM9 & NDB9r & NBF).
        pose proof POST9n as ((_ & _ & _ & _ & LBR9 & _) & _).
        assert (NDL9 : List.NoDup (map blk_id LBL9)).
        { pose proof (RMIP.RHEAP_blocks_nodup_proof _ _ _ HP9) as ND. rewrite !map_app in ND.
          apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (LKEEP : ZliftSRefileP.gz_lkeep d7 d9 LBL8 LBL9) by exact LKEEP9.
        destruct (ZliftSRefileP.refile_lbl d7 d9 FR6 nb LBL8 LBL9 DB9 LBLR8 LBR9 ND8 NDB9r NDL9 LKEEP) as (NL & ELBL & LRNL).
        destruct (GzRefileMachSU.refile_machU hp F d7 d9 st5 st9 m' m9 c6 (blk0 :: LA8') LBL8 LBL9 (ac_sp F - SU_DS_FRAME) fc9
                    slot g g' 16 AOK ltac:(unfold GzArmCallSU.gzarm_spU; clear - SPR DP; lia) MNL8 POST9n
                    SL HPG7 BI8 PERM8 ND8 LBLR8 RF9c) as (M2 & M3).
        assert (DHR : d_h dR = set_nthN slot (d_h d7)
                        {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d7) h_empty) |}).
        { change (d_h dR) with (set_nthN slot (d_h d9) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
          rewrite XH9, DH7, <- EE. reflexivity. }
        assert (LRR : librep m9 dR (pws c6) (blk0 :: LA8') LBL9).
        { pose proof (LR_ZTINV _ _ _ _ _ LR8) as ZTI8.
          pose proof ZTI8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM8 & ER8).
          eapply (LR_REFILE_GZ m' m9 d7 dR (pws c6) (blk0 :: LA8') LBL8 LBL9 slot g g' (DslZlibS.zt_sys (d_t d9))
                    (DslZlibS.zt_errno (d_t d9)) FR6 nb NL);
            [ exact LR8 | exact SL | exact HPG7 | exact DHR | exact XT9 | exact XA9 | exact FINC | exact DB9 | exact ELBL
            | exact LRNL | exact ND8 | exact NDB9r | (rewrite DHR; exact PERM9) | idtac | exact HINV9 | exact M2
            | exact M3 ].
          eapply (SU_A37_proof.ztinv_refileU d7 dR slot _ (DslZlibS.zt_sys (d_t d9)) (DslZlibS.zt_errno (d_t d9)) ZTI8 XT9 DHR).
          - intros z ds E. cbn in E. discriminate E.
          - intros z s0 E. cbn in E. discriminate E.
          - intros g0 E. cbn in E. injection E as <-. cbn [h_n]. rewrite MODEg', DH7, <- EE. exact (GSM8 e g EIN HPG).
          -  
            refine (eq_ind_r GzRdErrno.erange (GzWrErrno.gzprintf_x_errno ZHooksD.G0 _ _ _ (ZHooksS.gs0 d7) _ gh' _ EQR) ZE9).
            exact ER8. }
        assert (E9x : nth (N.to_nat slot) (d_h d9) h_empty = e).
        { rewrite XH9, DH7, <- nthN_nth. symmetry. exact EE. }
        assert (HSR : hs_rel hp (set_nthN slot (d_h d9) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                        (mv_h c6)).
        { assert (HS9 : hs_rel hp (d_h d9) (mv_h c6)) by (clear - REL9; unfold vm_rel in REL9; tauto).
          rewrite set_nthN_set_nth. apply (SU_A37_proof.hs_rel_set_nth38 hp _ _ _ _ h_empty HS9).
          rewrite E9x. intros [[kq p0] n] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
          rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; lia|]. split; [exact Hr | exact Hn]. }
        assert (WFR : vm_wf dR).
        { apply SU_A37_proof.vm_wf_sd_h38;
            [exact WF9 | rewrite set_nthN_set_nth, SU_A37_proof.set_nth_length38; exact (vw_h_len _ WF9) |].
          pose proof (vw_h _ WF9) as FH9. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
          destruct (SU_A37_proof.In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
          - assert (EIN9 : In e (d_h d9)) by (rewrite XH9; exact EIN).
            pose proof (proj1 (Forall_forall _ _) FH9 e EIN9) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
            split; [exact K1 | exact N1].
          - exact (proj1 (Forall_forall _ _) FH9 x Hx'). }
        assert (RELR : vm_rel hp (ac_pay F) (ac_cfg F) dR c6) by (apply SU_A37_proof.vm_rel_sd_h38; [exact REL9 | exact HSR]).
        assert (GZBR : forall i g0, (i < 16)%N -> h_p (nthN i (d_h dR) h_empty) = Some (ZO_gz g0) ->
                         GzBoundS.gz_runU (d_steps dR) g0).
        { intros i g0 Hi Hg. change (d_steps dR) with (d_steps d9).
          change (d_h dR) with (set_nthN slot (d_h d9) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}) in Hg.
          rewrite nthN_nth, set_nthN_set_nth in Hg.
          destruct (N.eq_dec i slot) as [->|NEi].
          - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF9); lia).
            cbn in Hg. injection Hg as <-. rewrite XS9, MS7.
            destruct (GROW (proj1 RUNg)) as (LOWg' & SUMg').
            replace (d_steps d) with (d_steps d - 1 + 1) by lia.
            apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g'); [lia| exact RUNg| exact LOWg'|].
            unfold GzBoundS.GZ_STEP. clear - SUMg' R0B. lia.
          - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
            rewrite <- nthN_nth in Hg. exact (GZB9 i g0 Hi Hg). }
        assert (MNLR : MemInvSUcNL hp F dR st9 m9 c6 (blk0 :: LA8') LBL9 (Z_to_bv 64 (DslZlibS.zt_errno (d_t dR)))).
        { split; [exact V9|]. split; [exact RELR|]. split; [exact WFR|]. split; [exact CH9|]. split; [exact SCR9|].
          split; [exact HP9|]. split; [exact BRK9|]. split; [exact AEF9|]. split; [exact SO9'|]. split; [exact PAY9|].
          split; [exact CFG9|]. split; [exact B19|]. split; [exact B29|]. split; [exact B39|]. split; [exact ERR9|].
          split; [exact SOP9|]. split; [exact PRE9|]. split; [exact SYS9|]. split; [exact SB9|]. split; [exact MEMI9|].
          split; [exact ST9|]. split; [exact AUX9|]. split; [exact GZBR | exact AST9]. }
        assert (MCI9 : MemInvSUc librep hp F dR st9 m9 c6).
        { apply (proj2 (MemInvSUc_NL librep hp F dR st9 m9 c6)). exists (blk0 :: LA8'), LBL9. split; [exact MNLR | exact LRR]. }
        assert (STG : stk psegsUS mG (ac_lo F) (ac_sp F)).
        { assert (SPRG : ac_lo F <= ac_sp F - SU_DS_FRAME + 128 /\ ac_sp F - SU_DS_FRAME + 132 <= ac_sp F)
            by (clear - ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
          destruct (stk_split psegsUS m9 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST9
                      ltac:(clear - SPRG; lia)) as [SA7 SB7].
          destruct (stk_split psegsUS m9 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                      ltac:(clear - SPRG; lia)) as [_ SC7].
          pose proof (stk_of_rw_cells psegsUS mG _ _ CEG) as SM7. rewrite SU_A37_proof.cells_size_C4_38 in SM7.
          replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM7 by (clear; lia).
          eapply (stk_merge psegsUS mG (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
            [ eapply (stk_transport_disjoint psegsUS);
                [exact SA7 | exact MU9G | exact WM9G | cbn [disjoint_from]; first [ (clear; lia) | lia ]]
            | eapply (stk_merge psegsUS mG _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
                [ exact SM7
                | eapply (stk_transport_disjoint psegsUS);
                    [exact SC7 | exact MU9G | exact WM9G | cbn [disjoint_from]; first [ (clear; lia) | lia ]]
                | clear - SPRG; lia ]
            | clear - SPRG; lia ]. }
        assert (VG : VAT psegsUS mG (ac_sp F + SU_V_OFF) c6).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V9 | exact MU9G | exact WM9G |].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
        eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F dR dR st9 m9 mG
                  [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c6 c6);
          first [ exact AOK | exact MCI9 | exact MU9G | exact WM9G | exact MIG | exact STG | exact VG | exact RELR
                | exact WFR | reflexivity | apply Z.le_refl
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *;
                   first [ (clear; lia) | lia ])
                | (match goal with |- ?G => idtac "MCIG_LEFT" G end; fail 1) ]. }
      idtac "SU48_POST_MCIG".
       
      assert (LXG : rw_cells psegsUS mG (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m9 _ _ 0 1 SPL9) as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsUS);
          [exact X| exact MU9G| exact WM9G| cbn [cells_size csize disjoint_from]; first [ (clear; lia) | lia ]]. }
      assert (LYG : rw_cells psegsUS mG (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m9 _ _ 2 1 SPL9) as X. cbn in X.
        eapply (rw_cells_transport psegsUS);
          [exact X| exact MU9G| exact WM9G| cbn [cells_size csize disjoint_from]; first [ (clear; lia) | lia ]]. }
      assert (LOCG : rw_cells psegsUS mG (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
      { apply SU_A37_proof.locals_merge; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS mG _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
        split; [exact LXG|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS mG _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; clear; lia) end.
          exact CEG.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; clear; lia) end.
          exact LYG. }
      assert (SVG : rw_cells psegsUS mG (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (cells_size_map_C8_48 sv) as CS. rewrite LSV in CS.
        eapply (rw_cells_transport psegsUS);
          [| exact MU9G| exact WM9G| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; clear - CS; lia].
        eapply (DrvAgree.rw_cells_magree psegsUS _ m' m9); [exact MAG9| exact SV'|].
        intros a Ha. unfold SU_DS_SAVES_OFF in *. clear - Ha CS; lia. }
      assert (FRG : rw_cells psegsUS mG (ac_sp F - SU_DS_FRAME)
                      ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS mG _ _ _)). split; [exact LOCG|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
        exact SVG. }
       
      assert (RCR : -2^31 <= r < 2^31).
      { destruct RES9 as [RE|[RE|[RE|RE]]]; rewrite RE;
          [exact ERZ | clear; lia | unfold GzPrintf_m.Z_STREAM_ERROR; clear; lia | clear - R0B; lia]. }
      assert (OBR : d_out_bytes dR + 239 < 2^63).
      { assert (E : d_out_bytes dR = d_out_bytes d7) by (subst dR; rewrite ZX9; reflexivity).
        destruct ROOM8 as (_ & _ & RM83). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM83. clear - E RM83; lia. }
      idtac "SU48_POST_NOTECALL".
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) dR st9 mG c6
                  SU_A48_note.ZF_gz_printf48
                  (SU_A48_note.ps48_line (Z.of_N k) wc r (GzStateS.gz_err g'))
                  (SU_A48_note.ps48_args (Z.of_N k) wc r (GzStateS.gz_err g'))
                  S48_NOTE_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
          [ exact AOK
          | exact MCIG
          | exact FRG
          | pose proof (cells_size_map_C8_48 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize]; unfold SU_DS_FRAME in *;
            clear - CS; lia
          | unfold SU_DS_FRAME; clear - A16; lia
          | first [ (clear; lia) | lia ]
          | first [ (clear - ALO ARS ATR AB48 A16; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia)
                  | (unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia) ]
          | cbn [u64s map app concat]; apply bytes_at_nil;
            first [ (clear - ALO ARS ATR AB48 A16 AR'; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)
                  | (unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia) ]
          | exact SU_A48_note.ps48_fmt_static
          | apply SU_A48_note.ps48_args_static; [clear - KR; lia | clear - WCR; lia | exact RCR | exact ERZ]
          | apply SU_A48_note.ps48_renders_args; [clear - KR; lia | clear - WCR; lia | exact RCR | exact ERZ]
          | apply SU_A48_note.ps48_fp_calls_args
          | apply SU_A48_note.ps48_line_len
          | apply SU_A48_note.ps48_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; clear; lia
          | exact OBR
          | exact FRM9 ]. }
      cbv beta. intros [] dN stN msN PON.
      destruct PON as (n9a & n9b & n9c & n9d & n9e & n9f & n9g & n9h & n9i & n9j & n9k & n9l & n9m & n9n & n9o & FRN & fcN & mN
                       & -> & FCN & EdN & MCN & FRMN & PRGN & MUN & WMN).
      cbn [snd] in EdN. subst dN. cbn [snd] in MCN.
      idtac "SU48_POST_AFTERNOTE".
       
      assert (PC9 : d_pc d9 <= d_fe d9) by (rewrite ZX9; cbn; exact PC7).
      assert (MF79 : mf 16 d7 d9).
      { clear - ZX9 AN79 PC7. clearbody d7. rewrite ZX9. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (MF9R : mf 0 d9 dR).
      { clear - PC9. subst dR. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (PCR : d_pc dR <= d_fe dR) by (subst dR; cbn; exact PC9).
      pose proof (SU_A48_note.ps48_line_len (Z.of_N k) wc r (GzStateS.gz_err g')) as LL1.
      assert (MFRN : mf 1 dR (PA_model.vnote_d true (SU_A48_note.ps48_line (Z.of_N k) wc r (GzStateS.gz_err g')) dR))
        by (apply PA_model.vnote_d_mf; [first [ (clear - LL1; lia) | lia ]| exact PCR]).
      assert (MF0N : mf (0 + 0 + 0 + 0 + 0 + 0 + 16 + 0 + 1) d
                       (PA_model.vnote_d true (SU_A48_note.ps48_line (Z.of_N k) wc r (GzStateS.gz_err g')) dR)).
      { eapply mf_trans; [| exact MFRN| clear; lia| clear; lia].
        eapply mf_trans; [| exact MF9R| clear; lia| clear; lia].
        eapply mf_trans; [exact M7| exact MF79| clear; lia| clear; lia]. }
      assert (AFN : arm_frame d (PA_model.vnote_d true (SU_A48_note.ps48_line (Z.of_N k) wc r (GzStateS.gz_err g')) dR))
        by (eapply mf_arm_frame; [exact MF0N| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]).
       
      assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
      { intros b a Hb Hr. pose proof (RMIP.RHEAP_block_range_proof _ _ _ _ HP8 (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _).
        first [ (clear - R4 Hr ALO ARS ATR AB48 A16; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
      assert (GT8 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME)
        by first [ (clear - ALO ARS ATR AB48 A16 AR'; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia)
                 | (unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia) ].
      assert (PR9Z : presSU F (winArmSU F) m9 mZ).
      { eapply presSU_of_munchG48; [exact KB8| exact GT8| exact MUZ| exact WMZ|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; clear - Hq; lia| clear - Hq; lia]. }
      assert (PRZG : presSU F (winArmSU F) mZ mG).
      { eapply presSU_of_munchG48; [exact KB8| exact GT8| exact MUG| exact WMG|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; clear - Hq; lia| clear - Hq; lia]. }
      assert (PR0N : presSU F (winArmSU F) m mN).
      { eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG48; [exact PRGN| intros q X; left; exact X]].
        eapply PA_fr_lib.presSU_trans; [| exact PRZG].
        eapply PA_fr_lib.presSU_trans; [| exact PR9Z].
        eapply PA_fr_lib.presSU_trans; [exact PR'| exact PRS9]. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRMN) as [LON SVN].
      match type of SVN with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SVN
          by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
      idtac "SU48_POST_EXIT".
       
      rewrite (ret_pc_even S48_RET_NOTE) by (unfold S48_RET_NOTE; cbn; lia).
      apply implMD_ret.
      eapply (ss48_s10 _ (ac_sp F - SU_DS_FRAME) r mN FRN fcN); [exact RCR|].
      apply evt_done.
      unfold arm_postSU. cbv beta iota.
      assert (S1E : (if r <? 1 then 1 else 0) = (if r <=? 0 then DSL_LIBERR else DSL_OK)).
      { cbv [DSL_OK DSL_LIBERR]. destruct (Z.ltb_spec r 1); destruct (Z.leb_spec r 0); first [reflexivity | (clear - H H0; lia)]. }
      rewrite S1E.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FCN|].
      split; [destruct (Z.leb_spec r 0); cbv [DSL_OK DSL_LIBERR]; try (clear; lia)|].
      split; [eexists; exact MCN|].
      split; [exact SVN|].
      split; [exact LON|].
      split; [exact PR0N| exact AFN].
  Qed.

   
  Lemma disp48_body :
    forall (F : actxSU),
    forall (d : DS),
    forall (t0 a0 a2 a5 a7 s4 : word),
    forall (sv : list word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : @suactx_ok rc F),
    forall (c : vmc),
    forall (ROOM : arm_room d),
    forall (LSV : @length word sv = 13%nat),
    forall (FRM : frm0 fc),
    forall (GR : gz_roomSU d),
    forall (XK : ExitKitUS.exit_kitSU m),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : @ATOP rc <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME),
    forall (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F),
    forall (AB48 : ac_ab F <= 2 ^ 47),
    forall (w : option (N * handle zobj)),
    forall (y1 y11 y12 y13 y14 y15 : word),
    let d2 : DS := @sd_pc bptr zt zobj d (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d) in
    let c2 : vmc := set_pc c (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d) in
    let pv : Z := match w with | @Some _ (slot, _) => @nthN Z slot (pws c) 0 | @None _ => 0 end in
    forall (A0R : 0 <= pv < 2 ^ 64),
    forall (FOUND : match w with | @Some _ (slot, e) => (slot < 16)%N ∧ e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj) ∧ @h_kind zobj e = K_GZ ∧ @h_p zobj e ≠ @None zobj ∧ hp (@h_p zobj e) (@nthN Z slot (pws c) 0) ∧ 0 < @nthN Z slot (pws c) 0 | @None _ => True end),
    forall (y21 y22 y23 : word),
    let d3 : DS := SU_A37_proof.chd_m d2 in
    let c3 : vmc := set_pc c2 (u8_pc c2) in
    let ub : Z := SU_A37_proof.chb_m d2 in
    forall (CHB : 0 <= ub < 256),
    let P3 : list byte := to_bytes (@d_prog bptr zt zobj d3) in
    let xv : Z := (SU_A11_lib.u32D d3).1 in
    let d4 : DS := (SU_A11_lib.u32D d3).2 in
    let c4 : vmc := set_pc c3 (U32S.u32_pc c3 P3) in
    forall (XVE : U32S.u32_val c3 P3 = xv),
    forall (KH4 : @d_h bptr zt zobj d4 = @d_h bptr zt zobj d3),
    forall (bs : list Z),
    forall (st5 : PState),
    let dt : DS := (A26S.takeD 255 d4).2 in
    forall (DK5 : PA_model.dkeep d4 dt),
    forall (p : bptr),
    forall (A : Z),
    forall (RBR : @rblock_range rc A (16 + @zlength Z bs)),
    let dg : DS := @dsl_zalloc_spec_r2.zgrant zt zobj dt p (16 + @zlength Z bs) in
    forall (BSL : 1 <= @zlength Z bs <= Z.of_N 255 + 1),
    forall (BSB : @Forall Z (λ v : Z, 0 <= v < 256) bs),
    forall (BS0 : @In Z 0 bs),
    forall (ZA : @d_arena bptr zt zobj dg = (p, 16 + @zlength Z bs) :: @d_arena bptr zt zobj dt),
    forall (ZH : @d_h bptr zt zobj dg = @d_h bptr zt zobj dt),
    forall (MFg : mf (0 + 0 + 0 + 0 + 0) d dg),
    let c6 : vmc := set_pc (zalloc_siteA_r2.zgrow_c (DU.Sp.H_take.take_vmc c4 (to_bytes (@d_prog bptr zt zobj d4)) (Z.of_N 255)) A (16 + @zlength Z bs)) (H16S.u16_pc (zalloc_siteA_r2.zgrow_c (DU.Sp.H_take.take_vmc c4 (to_bytes (@d_prog bptr zt zobj d4)) (Z.of_N 255)) A (16 + @zlength Z bs)) (to_bytes (@d_prog bptr zt zobj dg))) in
    forall (MF6 : mf 0 dg (A26S.u16D dg).2),
    forall (DI6 : dinv (A26S.u16D dg).2),
    forall (WR6 : 0 <= (A26S.u16D dg).1 < 65536),
    forall (DK6 : PA_model.dkeep dg (A26S.u16D dg).2),
    let Q48 : machine_state → Prop := λ ms' : machine_state, @implM PState psegsUS (Z * DS) (match GzPrintfArmS.gz_of w with | @Some _ (slot, hn, g) => ' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzPrintf_m.gzprintf_x ZHooksS.zgS hk g (GzPrintfArmS.pf_fmt (if (9 =? 0)%N then 0%N else (Z.to_N ub mod 9)%N)) (GzPrintfArmS.pf_args (if (9 =? 0)%N then 0%N else (Z.to_N ub mod 9)%N) xv (GzPutArmsS.cstr_before_nul bs) (if GzPrintfArmS.ASTR_MAX <? (A26S.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26S.u16D dg).1)));; @GzPrintfArmS.gz_hstore PState bptr slot K_GZ (ZO_gz g') hn;;; @znote PState bptr ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))))) ++ udecZ (Z.of_N (if (9 =? 0)%N then 0%N else (Z.to_N ub mod 9)%N)) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ udecZ (if GzPrintfArmS.ASTR_MAX <? (A26S.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26S.u16D dg).1) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzPrintfArmS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <=? 0 then DSL_LIBERR else DSL_OK) | @None _ => @ret PState bptr zt zobj Z DSL_SKIP end (A26S.u16D dg).2) st5 (@arm_postSU rc librep hp F 48 d m sv (wz (ac_gp F)) (wz RATP)) ms' in
    forall (XB : 0 <= U32S.u32_val c3 P3 < 2 ^ 32),
    forall (m' : mem) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word), MemInvSUc librep hp F (snd (A26S.u16D dg)) st5 m' c6 -> mem_inv psegsUS m' -> rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) -> (exists lc, rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 lc]) -> presSU F (winArmSU F) m m' -> pv <> 0 -> rw_cells psegsUS m' (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)] -> rw_cells psegsUS m' SU_SC_ASTR [CB 40001 (repeat (Z_to_bv 8 (65 mod 256)) 40000 ++ [Z_to_bv 8 0])] -> evt psegsUS Q48 (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz pv) (Z_to_bv 64 (if fst (A26S.u16D dg) <? 40000 then fst (A26S.u16D dg) else 40000)) (Z_to_bv 64 (U32S.u32_val c3 P3)) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 ub) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 S48_DISP) fc None m' (seg_rom psegsUS)).
  Proof.
    intros F d t0 a0 a2 a5 a7 s4 sv FR fc m AOK c ROOM LSV FRM GR XK A16 ALO ARS ATR AB48 w y1 y11 y12 y13 y14 y15 d2 c2 pv A0R FOUND y21 y22 y23 d3 c3 ub CHB P3 xv d4 c4 XVE KH4 bs st5 dt DK5 p A RBR dg BSL BSB BS0 ZA ZH MFg c6 MF6 DI6 WR6 DK6 Q48 XB.
    intros m' x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31
               MC' MI' SV' LC' PR' PNZ CBS' SCF'.
         
        destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
        assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
        destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
        set (d7 := snd (A26S.u16D dg)) in *.
         
        pose proof DK6 as (_ & _ & _ & KH6 & _).
        pose proof (SU_A37_proof.chd_fields d2) as (_ & FH & _).
        pose proof DK5 as (_ & _ & _ & KHt & _).
        assert (DH7 : d_h d7 = d_h d).
        { unfold d7. rewrite KH6, ZH, KHt, KH4. unfold d3. rewrite FH. unfold d2. apply sd_pc_h48. }
         
        pose proof MC' as (LA7 & LBL7 & V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & CB7 & LR7 & _).
        destruct (LR_KINDS m' d7 (pws c6) LA7 LBL7 LR7) as (KE & KG & _).
        assert (EIN : In e (d_h d7)).
        { rewrite DH7, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF7) as HL. rewrite DH7 in HL. lia. }
        pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
        destruct (proj1 KGZ HK) as (g & HPG).
        assert (HPG7 : h_p (nthN slot (d_h d7) h_empty) = Some (ZO_gz g)) by (rewrite DH7, <- EE; exact HPG).
        assert (PWS7 : pws c6 = pws c) by (unfold pws; reflexivity).
         
        destruct (proj1 (MemInvSUc_NL librep hp F d7 st5 m' c6) MC') as (LA8 & LBL8 & MNL8 & LR8).
        pose proof MNL8 as (V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & BRK8 & AEF8 & SO8 & PAY8 & CFG8 & B18 & B28 & B38 & ERR8
                            & SOP8 & PRE8 & SYS8 & SB8 & MEMI8 & ST8 & AUX8 & GZB8 & AST8).
        pose proof DK6 as (_ & _ & _ & _ & KT6 & KA6 & KB6 & KS6 & KN6 & KOB6 & _).
        unfold d7 in CH8. rewrite KA6, ZA in CH8.
        destruct LA8 as [|[[b0 A0] n0] LA8']; [cbn in CH8; contradiction|].
        cbn [arena_chain] in CH8. destruct CH8 as (Eb0 & En0 & EA0 & _). subst b0 n0.
        assert (EA : A0 = A) by (rewrite <- EA0; reflexivity). subst A0.
        set (blk0 := (p, A, 16 + zlength bs) : block) in *.
        destruct (LR_KINDS m' d7 (pws c6) _ LBL8 LR8) as (_ & KG8 & _).
        pose proof (KG8 slot g SL HPG7) as HINV8. rewrite PWS7, <- PVE in HINV8.
        assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
        assert (PTR : 0 < pv /\ pv mod 8 = 0).
        { split; [lia|].
          destruct HINV8 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & BI & _) & _).
          destruct BI as (k & Lk & Ak & Sk).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
          pose proof (RMIP.RHEAP_block_range_proof _ _ _ _ HP8
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
          rewrite <- Ak. Z.div_mod_to_equations. lia. }
        destruct (LR_BLKS _ _ _ _ _ LR8) as [PERM8 LBLR8].
        assert (NDL8 : List.NoDup (map blk_id LBL8)).
        { pose proof (RMIP.RHEAP_blocks_nodup_proof _ _ _ HP8) as ND. rewrite !map_app in ND.
          apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (ND8 : List.NoDup (map fst (d_blocks d7))) by exact (proj2 (di_ids _ DI6)).
        pose proof (GzInHeapS.gz_in_heap_slotS d7 [] LBL8 slot g HPG7 ND8 PERM8 LBLR8 NDL8) as GIH.
         
        assert (M7 : mf (0 + 0 + 0 + 0 + 0 + 0) d d7) by (apply (mf_trans (0 + 0 + 0 + 0 + 0) 0 d dg d7); [exact MFg| exact MF6| lia| lia]).
        pose proof (mf_alloc_n _ _ _ M7) as MN7. pose proof (mf_out_bytes _ _ _ M7) as MO7. pose proof (mf_steps _ _ _ M7) as MS7.
        assert (ROOM8 : arm_room d7).
        { pose proof (vw_cur _ WF8) as CUR8. destruct ROOM as (RM1 & RM2 & RM3). split; [lia|]. split; lia. }
        pose proof (GzArmCallSU.gzarm_sp_roomU F GzPrintfSUw.GZPRINTF_DEPTH_U AOK
                      ltac:(split; apply Z.leb_le; vm_compute; reflexivity)) as (SPR & SP16).
        unfold GzArmCallSU.gzarm_spU in SPR, SP16.
         
        destruct GR as (GR1 & GR2).
        pose proof (GR2 slot g SL HPGd) as RUNg.
        pose proof (vw_steps _ WF8) as STP8. pose proof (vw_budget _ WF8) as BUD8. pose proof (vw_step_max _ WF8) as SMX8.
        assert (SUM62 : GzBoundS.gz_sum g < 2^62).
        { destruct RUNg as (_ & SUMg). unfold GzBoundS.GZ_STEP in SUMg. rewrite MS7 in STP8.
          destruct SMX8 as [SX|[SX|[SX|SX]]]; rewrite SX in BUD8; first [ (clear - SUMg STP8 BUD8; lia) | lia ]. }
         
        destruct (SU_A47_lib.cstr_split47 bs BS0) as (rest & BSE).
        pose proof (SU_A47_lib.cstr_bytes47 bs BSB) as STRB.
        pose proof (SU_A47_lib.cstr_len47 bs BS0) as STRL.
        set (str := GzPutArmsS.cstr_before_nul bs) in *.
        assert (BSL' : 1 <= zlength bs <= 256) by (change (Z.of_N 255) with 255 in BSL; lia).
        assert (BLS : GzWrite_m.byte_list str).
        { unfold GzWrite_m.byte_list. refine (Forall_impl _ _ STRB). intros v Hv. cbv beta in *. lia. }
        assert (SLEN : Z.of_nat (length str) + 1 <= zlength bs) by (unfold zlength; lia).
        assert (BYS : bytes_at psegsUS m' (A + 16) (map (Z_to_bv 8) (str ++ [0]))).
        { destruct CBS' as [[_ X] _]. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X.
          replace (map (fun v => Z_to_bv 8 v) bs) with (map (Z_to_bv 8) (str ++ [0]) ++ map (Z_to_bv 8) rest) in X
            by (rewrite <- map_app, <- app_assoc; cbn [app]; rewrite <- BSE; reflexivity).
          exact (proj1 (proj1 (bytes_at_app psegsUS m' (A + 16) _ _) X)). }
        assert (SR : 0 < A + 16 /\ A + 16 + Z.of_nat (length str) + 1 <= A + 16 + zlength bs /\ A + 16 + zlength bs < 2^64).
        { pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5). unfold zlength in *. lia. }
        assert (INB0 : In blk0 ((ac_lb F ++ blk0 :: LA8') ++ LBL8)).
        { apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
        assert (INH0 : In blk0 (ac_lb F ++ (blk0 :: LA8') ++ LBL8)).
        { apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        assert (RX0 : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
                        blk_addr blk0 <= x < blk_addr blk0 + blk_size blk0).
        { intros x Hx. unfold blk0. cbn. lia. }
        assert (XS0 : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
                        ~ GzCallP.gz_xsys AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RATP) x).
        { intros x Hx. unfold GzCallP.gz_xsys.
          exact (GzRheapLawsU.gz_heap_apart_xsys_U st5 _ m' x HP8 (ex_intro _ blk0 (conj INH0 (RX0 x Hx)))). }
        assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d7) LBL8) pv g a -> in_block LBL8 a).
        { intros a [Ha|(b & k & Hb & _ & Lk & Hr)].
          - destruct HINV8 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                                & BI & _) & _).
            destruct BI as (k & Lk & Ak & Sk). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| lia].
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
        

        assert (NOTFP : forall x,
                   A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 + (- (A + 16 + Z.of_nat (length str) + 1)) mod 8 ->
                   ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d7) LBL8) pv g x).
        { intros x Hx FP. apply XIN in FP. destruct FP as (k & Hk & Hr).
          assert (NDA : List.NoDup (map blk_id ((blk0 :: LA8') ++ LBL8))).
          { pose proof (RMIP.RHEAP_blocks_nodup_proof _ _ _ HP8) as ND. rewrite map_app in ND.
            apply NoDup_app_remove_l in ND. exact ND. }
          pose proof (SU_A47_lib.nodup_app_ne47 _ _ blk0 k NDA (or_introl eq_refl) Hk) as NE.
          assert (INK : In k (ac_lb F ++ (blk0 :: LA8') ++ LBL8))
            by exact (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hk)))).
          pose proof (RMIP.RHEAP_block_range_proof _ _ _ _ HP8 INK) as (_ & KAL & _).
          destruct (RMIP.RHEAP_blocks_disjoint_proof _ _ _ blk0 k HP8 INH0 INK NE) as [DJ|DJ].
          - assert (PADK : A + 16 + Z.of_nat (length str) + 1 + (- (A + 16 + Z.of_nat (length str) + 1)) mod 8
                             <= blk_addr k).
            { apply pad8_le48; [unfold blk0 in DJ; cbn in DJ; clear - DJ SLEN; lia| exact (mod16_mod8_48 _ KAL)]. }
            clear - PADK Hx Hr. lia.
          - unfold blk0 in DJ; cbn in DJ. clear - DJ Hx Hr. lia. }
        assert (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
        { intros WM. destruct HINV8 as (_ & _ & HW). exact (proj1 (proj2 (HW WM))). }
        idtac "SU48_DISP_SETUP2".
         
        set (wc := if GzPrintfArmS.ASTR_MAX <? fst (A26S.u16D dg) then GzPrintfArmS.ASTR_MAX else fst (A26S.u16D dg)).
        assert (WCR : 0 <= wc <= 40000).
        { unfold wc, GzPrintfArmS.ASTR_MAX. destruct (Z.ltb_spec 40000 (fst (A26S.u16D dg))); lia. }
        assert (WCE : (if fst (A26S.u16D dg) <? 40000 then fst (A26S.u16D dg) else 40000) = wc).
        { unfold wc, GzPrintfArmS.ASTR_MAX.
          destruct (Z.ltb_spec (fst (A26S.u16D dg)) 40000); destruct (Z.ltb_spec 40000 (fst (A26S.u16D dg))); lia. }
        rewrite WCE, XVE.
        assert (XB' : 0 <= xv < 2^32) by (rewrite <- XVE; exact XB).
        assert (SLN255 : (length str <= 255)%nat) by lia.
         
        assert (SSP8 : exists can, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.ssp_cells m' can).
        { pose proof HP8 as (st0 & LB0 & _ & _ & MREP & _). destruct MREP as (_ & _ & (_ & _ & _ & G1 & G2) & _).
          eexists. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.ssp_cells. split; [exact G1| exact G2]. }
        destruct SSP8 as (can8 & SSP8).
        assert (STALL8 : str_outSU F (blk0 :: LA8') GzVprintfSU.STALL_A_U (Prelim.zlength GzPrintf_m.STALL_MSG + 1)).
        { split; [unfold Prelim.zlength; lia|]. intros x Hx. right; right; right. exact (stall_ro48 x Hx). }
         
        assert (STRARG : GzVprintfSU.arg_vpU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU m'
                           (GzCallConcU.gzc_bmapU (d_blocks d7) LBL8) pv g ((ac_lb F ++ blk0 :: LA8') ++ LBL8)
                           (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz RATP) (Z_to_bv 64 (A + 16)) (Printf_model.PA_s str)).
        { cbn [GzVprintfSU.arg_vpU].
          assert (UAS : bv_unsigned (Z_to_bv 64 (A + 16)) = A + 16) by (apply unsigned_lit; clear - SR; lia).
          rewrite UAS.
          pose proof BYS as BYS2. rewrite map_app in BYS2. cbn [map] in BYS2.
          destruct (GzRheapLawsU.gz_rheap_slack_U st5 _ m' blk0 (A + 16) (map (Z_to_bv 8) str) HP8 INH0 BYS2
                      ltac:(unfold blk0; cbn; clear; lia)
                      ltac:(unfold blk0; cbn; rewrite length_map; clear - SLEN; unfold zlength in *; lia))
            as (slk & BSLK & LSLK).
          rewrite length_map in LSLK.
          pose proof (Z.mod_pos_bound (- (A + 16 + Z.of_nat (length str) + 1)) 8 ltac:(lia)) as NBS.
          set (nS := (- (A + 16 + Z.of_nat (length str) + 1)) mod 8) in *.
          assert (SLKE : slk = firstn (Z.to_nat nS) slk ++ skipn (Z.to_nat nS) slk) by (symmetry; apply firstn_skipn).
          assert (LFS : length (firstn (Z.to_nat nS) slk) = Z.to_nat nS) by (apply firstn_length_le; clear - LSLK NBS; lia).
          pose proof (RMIP.RHEAP_block_range_proof _ _ _ _ HP8 INH0) as (BRa & BRb & BRc & BRd & BRe).
          pose proof (@ATOP_range rc) as ARx. unfold ATOP_MIN, ATOP_MAX in ARx.
           
          assert (PADA : A + 16 + Z.of_nat (length str) + 1 + nS <= ATOP).
          { unfold nS. apply pad8_le48; [unfold blk0 in BRd; cbn in BRd; clear - BRd SLEN; lia|].
            exact (mod16_mod8_48 _ ATOP_al16). }
          exists (firstn (Z.to_nat nS) slk).
          split.
          { rewrite SLKE in BSLK. rewrite app_comm_cons, app_assoc in BSLK.
            exact (proj1 (proj1 (bytes_at_app psegsUS m' (A + 16) _ _) BSLK)). }
          split; [exact STRB|].
          unfold Prelim.zlength. rewrite LFS. rewrite Z2Nat.id by (clear - NBS; lia).
          split; [clear; lia|].
          split; [clear - SR; lia|].
          split; [unfold blk0 in BRd; cbn in BRd; clear - BRd ARx NBS SLEN; unfold zlength in *; lia|].
          split.
          { unfold GzCallP.gz_str_kept. intros x Hx.
            assert (Hx' : A + 16 <= x < A + 16 + Z.of_nat (length str) + 1) by (clear - Hx; lia).
            split; [right; right; exists blk0; split; [exact INB0| exact (RX0 x Hx')]| exact (XS0 x Hx')]. }
          split; [left; exact PADA|].
          intros x Hx. exact (NOTFP x ltac:(clear - Hx; lia)). }
         
        assert (WARG : GzVprintfSU.arg_vpU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU m'
                         (GzCallConcU.gzc_bmapU (d_blocks d7) LBL8) pv g ((ac_lb F ++ blk0 :: LA8') ++ LBL8)
                         (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz RATP) (Z_to_bv 64 wc) (Printf_model.PA_i wc)).
        { exact (slot_small48 wc ltac:(clear - WCR; lia)). }
        assert (ASTRARG : GzVprintfSU.arg_vpU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU m'
                            (GzCallConcU.gzc_bmapU (d_blocks d7) LBL8) pv g ((ac_lb F ++ blk0 :: LA8') ++ LBL8)
                            (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz RATP) (Z_to_bv 64 AddrUS.d_sc_astr)
                            (Printf_model.PA_s (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX)))).
        { pose proof astr_apart48 as (AP1 & AP2 & AP3 & AP4 & AP5 & AP6 & AP7 & AP8 & AP9 & AP10 & AP11 & AP12 & AP13 & AP14).
          cbn [GzVprintfSU.arg_vpU].
          assert (UAS : bv_unsigned (Z_to_bv 64 AddrUS.d_sc_astr) = AddrUS.d_sc_astr)
            by (apply unsigned_lit; clear - AP1 AP13; lia).
          rewrite UAS.
          assert (E4 : Z.to_nat GzPrintfArmS.ASTR_MAX = 40000%nat) by exact z2n_40000_48.
          assert (ZBE : F_fmt_fp_lib.zb (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX)) = repeat (Z_to_bv 8 (65 mod 256)) 40000).
          { rewrite E4. unfold F_fmt_fp_lib.zb. rewrite map_repeat. reflexivity. }
          assert (LR : Prelim.zlength (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX)) = 40000).
          { unfold Prelim.zlength. rewrite repeat_length, E4. exact n2z_40000_48. }
          rewrite ZBE, LR.
          pose proof SCF' as [[_ SX] _]. cbn [cells_bytes cbytes] in SX. rewrite app_nil_r in SX.
          unfold SU_SC_ASTR in SX.
           
          destruct (GzRheapLawsU.bytes_of_present m' 6 (AddrUS.d_sc_astr + 40001)
                      ltac:(clear - AP1; lia) ltac:(change (Z.of_nat 6) with 6; clear - AP13; lia)
                      (fun a Ha => astr_slack_present48 m' a ltac:(change (Z.of_nat 6) with 6 in Ha; clear - Ha; lia)))
            as (slk & LSK & BSK).
          exists slk.
          unfold Prelim.zlength. rewrite LSK. change (Z.of_nat 6) with 6.
          split.
          { replace (repeat (Z_to_bv 8 (65 mod 256)) 40000 ++ Z_to_bv 8 0 :: slk)
              with ((repeat (Z_to_bv 8 (65 mod 256)) 40000 ++ [Z_to_bv 8 0]) ++ slk) by (rewrite <- app_assoc; reflexivity).
            apply (proj2 (bytes_at_app psegsUS m' _ _ _)). split; [exact SX|].
            replace (AddrUS.d_sc_astr + Z.of_nat (length (repeat (Z_to_bv 8 (65 mod 256)) 40000 ++ [Z_to_bv 8 0])))
              with (AddrUS.d_sc_astr + 40001)
              by (rewrite length_app, repeat_length; cbn [length]; rewrite n2z_40001_48; reflexivity).
            exact BSK. }
          split.
          { apply Forall_forall. intros cz Hcz. apply repeat_spec in Hcz. subst cz. clear. lia. }
          split; [rewrite AP14; clear; lia|].
          split; [clear - AP1; lia|].
          split; [clear - AP13; lia|].
          split.
          { unfold GzCallP.gz_str_kept. intros x Hx. split.
            - right; left. split; [clear - Hx AP3 AP4; lia|].
              intros RS. destruct RS as [R|[R|[R|R]]]; far48 Hx R.
            - intros XS. destruct XS as [R|[R|R]]; [far48 Hx R| far48 Hx R|].
              destruct R as [R|R]; far48 Hx R. }
          split.
          { left. pose proof (@ATOP_range rc) as AR6. unfold ATOP_MIN, ATOP_MAX in AR6. clear - AP2 AR6. lia. }
          intros x Hx FP. apply XIN in FP. destruct FP as (k & Hk & Hr).
          pose proof (RMIP.RHEAP_block_range_proof _ _ _ _ HP8 (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hk)))))
            as (_ & _ & _ & _ & KIMG).
          assert (IL : AddrUS.img_lo <= AddrUS.d_sc_astr) by (apply Z.leb_le; vm_compute; reflexivity).
          assert (IH : AddrUS.d_sc_astr + 40007 <= AddrUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
          destruct KIMG as [KI|KI]; clear - IL IH Hx Hr KI; lia. }
        assert (FKG :forall j : N, ub mod 9 = Z.of_N j -> (Z.to_N ub mod 9)%N = j).
        { intros j Hj. pose proof (SU_A37_proof.choice_val ub 9 ltac:(lia)) as CV. cbn [Z.of_N] in CV. rewrite Hj in CV.
          first [ (apply N2Z.inj; exact CV) | lia ]. }
        

        assert (CALL : forall (k : N) (RA : Z) (rg2 rg3 rg4 rg5 rg6 rg7 : word),
            (Z.to_N ub mod 9)%N = k -> (k < 9)%N -> bv_unsigned (Z_to_bv 64 RA) mod 2 = 0 ->
            ret_pc (Z_to_bv 64 RA) = Z_to_bv 64 RA ->
            (forall (Q : machine_state -> Prop) (m0 : mem) (F0 : bvmap 5 word) (fc0 : bv 32)
                    (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30
                     y31 : word),
               evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                    F0 (Z_to_bv 64 S48_RET_GZP3) fc0 None m0 (seg_rom psegsUS)) ->
               evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                    F0 (Z_to_bv 64 RA) fc0 None m0 (seg_rom psegsUS))) ->
            GzVprintfSU.args_vpU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU m' (GzCallConcU.gzc_bmapU (d_blocks d7) LBL8)
              pv g ((ac_lb F ++ blk0 :: LA8') ++ LBL8) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz RATP) [rg2; rg3; rg4; rg5; rg6; rg7]
              (GzPrintfArmS.pf_args k xv str wc) ->
            Printf_ref2s.star_args_ok (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k xv str wc) ->
            Forall (fun a => match a with Printf_model.PA_g _ => False | _ => True end) (GzPrintfArmS.pf_args k xv str wc) ->
            evt psegsUS Q48 (MS (mkR (Z_to_bv 64 RA) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7
                                     (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (Z.of_N k)) (wz pv)
                                     (Z_to_bv 64 (S48_FMT (Z.of_N k))) rg2 rg3 rg4 rg5 rg6 rg7
                                     (wz pv) (Z_to_bv 64 wc) (Z_to_bv 64 xv) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 ub)
                                     x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                FR (Z_to_bv 64 AddrUS.f_gzprintf) fc None m' (seg_rom psegsUS))).
        { exact (call48_body F d t0 a0 a5 s4 sv FR fc m AOK c LSV FRM GR1 XK A16 ALO ARS ATR AB48 slot e y1 y11 y12 y13 y14 y15 A0R SL EE HK y21 y22 y23 bs st5 p A DI6 m' x5 x6 x7 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI' SV' LC' PR' DH7 EIN g HPG HPG7 LA8' LBL8 LR8 MNL8 WF8 HP8 SYS8 HINV8 PTR PERM8 LBLR8 ND8 GIH M7 MS7 ROOM8 SPR SP16 RUNg SUM62 STRB BLS SR XIN WOKW WCR XB' SLN255 can8 SSP8 STALL8). }
        eapply (ss48_s7 _ (ac_sp F - SU_DS_FRAME) ub xv (wz pv) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 wc) m' FR fc);
          [exact CHB| exact XB'| exact MI'| | | | | | | | | ].
         
        -  
          intros KK. apply (CALL 0%N S48_RET_GZP1 (Z_to_bv 64 (s32 xv)) x13 x14 x15 x16 x17 (FKG 0%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP1; cbn; lia.
          + exact (fun Q => ss48_s8a Q (ac_sp F - SU_DS_FRAME)).
          + cbn [GzVprintfSU.args_vpU GzVprintfSU.arg_vpU GzPrintfArmS.pf_args].
            split; [| exact I]. split; [apply sx32_range48; exact XB'| apply slot_s32_48].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK. apply (CALL 1%N S48_RET_GZP1 (Z_to_bv 64 (s32 xv)) x13 x14 x15 x16 x17 (FKG 1%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP1; cbn; lia.
          + exact (fun Q => ss48_s8a Q (ac_sp F - SU_DS_FRAME)).
          + cbn [GzVprintfSU.args_vpU GzVprintfSU.arg_vpU GzPrintfArmS.pf_args].
            split; [| exact I]. split; [exact XB'| apply slot_s32u_48; exact XB'].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK. apply (CALL 2%N S48_RET_GZP1 (Z_to_bv 64 (s32 xv)) x13 x14 x15 x16 x17 (FKG 2%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP1; cbn; lia.
          + exact (fun Q => ss48_s8a Q (ac_sp F - SU_DS_FRAME)).
          + cbn [GzVprintfSU.args_vpU GzVprintfSU.arg_vpU GzPrintfArmS.pf_args].
            split; [| exact I]. split; [exact XB'| apply slot_s32u_48; exact XB'].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK. apply (CALL 3%N S48_RET_GZP1 (Z_to_bv 64 (A + 16)) x13 x14 x15 x16 x17 (FKG 3%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP1; cbn; lia.
          + exact (fun Q => ss48_s8a Q (ac_sp F - SU_DS_FRAME)).
          + cbn [GzVprintfSU.args_vpU GzPrintfArmS.pf_args]. split; [exact STRARG| exact I].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK. apply (CALL 4%N S48_RET_GZP1 (Z_to_bv 64 (xv mod 256)) x13 x14 x15 x16 x17 (FKG 4%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP1; cbn; lia.
          + exact (fun Q => ss48_s8a Q (ac_sp F - SU_DS_FRAME)).
          + cbn [GzVprintfSU.args_vpU GzVprintfSU.arg_vpU GzPrintfArmS.pf_args].
            split; [| exact I]. rewrite (land255_mod xv) by lia.
            apply slot_small48. pose proof (Z.mod_pos_bound xv 256 ltac:(lia)). lia.
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK. apply (CALL 5%N S48_RET_GZP2 (Z_to_bv 64 (s32 xv)) (Z_to_bv 64 ((xv / 256) mod 256)) (Z_to_bv 64 (xv / 65536))
                               x15 x16 x17 (FKG 5%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP2; cbn; lia.
          + exact (fun Q => ss48_s8b Q (ac_sp F - SU_DS_FRAME)).
          + cbn [GzVprintfSU.args_vpU GzVprintfSU.arg_vpU GzPrintfArmS.pf_args].
            split; [split; [pose proof (sx32_range48 xv XB'); lia| apply slot_s32li_48]|].
            split; [rewrite (byte1_48 xv) by lia; apply slot_small48;
                    pose proof (Z.mod_pos_bound (xv / 256) 256 ltac:(lia)); lia|].
            split; [rewrite (half1_48 xv XB'); apply slot_small48; split; [apply Z.div_pos; lia|];
                    apply Z.div_lt_upper_bound; lia| exact I].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK.
          apply (CALL 6%N S48_RET_GZP3 (Z_to_bv 64 wc) (Z_to_bv 64 AddrUS.d_sc_astr) x14 x15 x16 x17 (FKG 6%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP3; cbn; lia.
          + intros; assumption.
          + cbn [GzVprintfSU.args_vpU GzPrintfArmS.pf_args]. split; [exact WARG| split; [exact ASTRARG| exact I]].
          + apply Printf_ref2s.star_args_ok_of_Forall. cbn [GzPrintfArmS.pf_args].
            apply Forall_cons; [exact (ltac:(clear - WCR; lia) : -1 <= wc)|].
            apply Forall_cons; [exact I| apply Forall_nil].
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK.
          apply (CALL 7%N S48_RET_GZP3 (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (A + 16)) x14 x15 x16 x17 (FKG 7%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP3; cbn; lia.
          + intros; assumption.
          + cbn [GzVprintfSU.args_vpU GzPrintfArmS.pf_args]. split; [exact STRARG| split; [exact STRARG| exact I]].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK. apply (CALL 8%N S48_RET_GZP3 (Z_to_bv 64 (s32 xv)) (Z_to_bv 64 (s32 xv)) x14 x15 x16 x17 (FKG 8%N KK) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply ret_pc_even; unfold S48_RET_GZP3; cbn; lia.
          + intros; assumption.
          + cbn [GzVprintfSU.args_vpU GzVprintfSU.arg_vpU GzPrintfArmS.pf_args].
            split; [split; [exact XB'| apply slot_s32u_48; exact XB']|].
            split; [split; [exact XB'| apply slot_s32u_48; exact XB']| exact I].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
  Qed.

  Theorem su48_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 48%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB48 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((48 =? 27)%N) with false. change ((28 <=? 48)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z48S. unfold GzPrintfArmS.op_gz_printf.
    rewrite S48_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'. apply ss48_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU48_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc48. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc48; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S48_RET_HGET) by (unfold S48_RET_HGET; cbn; lia).
     
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_48 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
    assert (LOC2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
     
    apply PA_fr_lib.implM_prefix'. apply ss48_s1. apply evt_done.
    eapply (SU_A37_proof.choice_stepSU librep hp LR_FRAME LR_VM 9%N _ F d2 st m2 c2 _ (ac_sp F - SU_DS_FRAME)).
    { exact AOK. }
    { exact MC2. }
    intros m3 y21 y22 y23 MC3 MU3 WM3 PR3 CHB MF3.
    rewrite (ret_pc_even S48_RET_U8) by (unfold S48_RET_U8; cbn; lia).
    set (d3 := SU_A37_proof.chd_m d2) in *. set (c3 := set_pc c2 (u8_pc c2)) in *.
    set (ub := SU_A37_proof.chb_m d2) in *.
     
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & G233).
    pose proof (PA_lib.u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & PPOS3 & PTOP3).
    pose proof REL3 as (E31 & E32 & E33 & E34 & E35 & _).
    set (P3 := to_bytes (d_prog d3)) in *.
    assert (PB3 : u8ro psegsUS m3 (mv_prog c3) P3) by (rewrite E31; exact PAY3).
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST3 ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL3 STH3].
    assert (PLO3 : mv_prog c3 + mv_prog_len c3 <= ac_lo F) by (clear - E31 E32 PTOP3 ALO; unfold zlength in *; lia).
    pose proof (SU_A11_lib.u32_simS hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (XV4 & REL4 & WF4 & K4).
    eapply (PA_lib.implMD_run_bind _ SU_A11_lib.u32D); [intros st0; apply SU_A11_lib.dsl_u32_run|].
    set (xv := fst (SU_A11_lib.u32D d3)) in *. set (d4 := snd (SU_A11_lib.u32D d3)) in *.
    apply PA_fr_lib.implM_prefix'.
    apply ss48_s2.
    eapply evt_cut.
    { eapply (U32S.dsl_u32_spec (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c3 P3 (ac_lo F) m3);
        [exact V3| exact PB3| exact MEMI3| exact PRE3| exact STL3| unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME, SU_V_OFF in *; lia| exact PLO3]. }
    cbv beta. intros ms4 POST4.
    unfold U32S.dsl_u32_post in POST4.
    destruct POST4 as (z1 & z11 & z12 & z13 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4 & STL4).
    rewrite (ret_pc_even S48_RET_U32) by (unfold S48_RET_U32; cbn; lia).
    assert (XVE : U32S.u32_val c3 P3 = xv) by (rewrite <- XV4; unfold U32S.u32_val; reflexivity).
    set (c4 := set_pc c3 (U32S.u32_pc c3 P3)) in *.
     
    assert (DI3 : dinv d3).
    { destruct (SU_A37_proof.chd_sd d2) as [x3 E3]. unfold d3 in *. rewrite E3 in *.
      pose proof (mf_pc _ _ _ MF3) as MP. pose proof (mf_fe _ _ _ MF3) as MFE.
      pose proof (vw_cur _ (di_wf _ DI2)) as CUR.
      apply dinv_sd_pc48; [exact DI2|]. clear - MP MFE CUR. destruct d2; cbn in *; lia. }
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (vw_cur _ (di_wf _ DI3)); lia).
    assert (MD4 : mf 0 d3 d4 /\ dinv d4).
    { unfold d4. pose proof (SU_A11_lib.u32D_prstepS d3) as S1.
      split; [exact (PA_model.prstep_mf _ _ S1 PC3)| exact (PA_model.prstep_dinv _ _ S1 PC3 DI3)]. }
    destruct MD4 as [MF4 DI4].
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STL4| eapply stk_transport_disjoint; [exact STH3| exact MU4| exact WM4| cbn; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia]).
    assert (DST4 : d_steps d4 = d_steps d3)
      by exact (af_steps _ _ (mf_arm_frame 0 d3 d4 MF4 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof K4 as (KP4 & KC4 & KFE4 & KH4 & KT4 & KA4 & KB4 & KS4 & KN4 & KOB4 & KOW4 & KDG4 & KTE4).
    assert (MC4 : MemInvSUc librep hp F d4 st m4 c4).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st m3 m4 _ c3 c4 AOK MC3 MU4 WM4);
        try first [exact MI4| exact ST4| exact V4| exact REL4| exact WF4| exact KA4| exact KH4| exact KT4| exact KB4| exact KP4
                  | exact KC4| exact KS4| exact KN4| exact DST4| exact (Z.eq_le_incl _ _ (eq_sym DST4))| reflexivity].
      unfold PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
     
    assert (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_48 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact SV2| exact MU3| exact WM3
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
    assert (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC2| exact MU3| exact WM3
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (FR4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS m4 _ _ _)). split; [exact LOC4|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
      exact SV4. }
     
    apply ss48_s3. apply evt_done.
    eapply implMD_bind.
    { eapply (cstr_siteG_SU_proof.cstr_siteG_SU_gen librep hp LR_FRAME LR_VM LR_ARENA RF_mallocE.rmalloc_spec_e
                towrite_proof_r2_proof.towrite_proof_r2 (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof librep hp)
                F 255%N d4 st m4 c4 (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv));
        first [ exact AOK | exact MC4 | exact DI4 | exact FR4 | exact FRM
              | (clear; lia)
              | (pose proof (cells_size_map_C8_48 sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
                 unfold SU_DS_FRAME in *; clear - CSV; lia)
              | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
              | (unfold SU_DS_FRAME; clear; lia)
              | (unfold cstr_siteG_SU.CSTR_DEPTH_SU, dsl_zalloc_spec_r2.ZALLOC_STACK, RMALLOC_STACK, ARM_STACK_SU,
                        SU_DS_FRAME in *; clear - ARS; lia)
              | (unfold S48_RET_CSTR; vm_compute; reflexivity)
              | (match goal with |- ?G => idtac "SU48_CSTR_LEFT" G end; fail 1) ]. }
    cbv beta. intros r d5 st5 ms5 PO5.
    unfold cstr_siteG_SU.cstrSU_post in PO5. cbv beta iota zeta in PO5.
    destruct PO5 as (q0 & q1 & q2 & qa0 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & m5
                     & -> & SO5 & FRM5 & PR5 & RP5 & DK5 & MF5 & DIt & RES5).
    rewrite (ret_pc_even S48_RET_CSTR) by (unfold S48_RET_CSTR; cbn; lia).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM5) as [LC5 SV5].
    match type of SV5 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV5 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
     
    destruct r as [bs|].
    -  
      destruct RES5 as (p & A & -> & -> & RBR & LIVE & MCG & CBS & BSL & BSB & BS0).
      set (dt := snd (A26S.takeD 255%N d4)) in *.
      pose proof (PA_zsite.zgrant_fields dt p (16 + zlength bs)) as (ZA & ZH & ZT & ZB & ZP & ZC & ZS32 & ZN & ZL & ZPC & ZFE & ZOB & ZR).
      set (dg := dsl_zalloc_spec_r2.zgrant dt p (16 + zlength bs)) in *.
      pose proof (SU_A35_proof.minvc_ungrant35 librep hp LR_ARENA F dg st5 m5 _ MCG) as MC5.
      assert (DIg : dinv dg)
        by (apply PA_zsite.zgrant_dinv; [exact DIt| unfold zlength in *; lia| exact LIVE]).
      assert (M4 : mf (0 + 0 + 0) d d4).
      { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF3| lia| lia]).
        apply (mf_trans (0 + 0) 0 d d3 d4); [exact M3| exact MF4| lia| lia]. }
      assert (MFg : mf (0 + 0 + 0 + 0 + 0) d dg).
      { apply (mf_trans (0 + 0 + 0 + 0) 0 d dt _); [apply (mf_trans (0 + 0 + 0) 0 d d4 dt); [exact M4| exact MF5| lia| lia]| | lia| lia].
        apply SU_A35_proof.zgrant_mf35. pose proof (vw_cur _ (di_wf _ DIt)). lia. }
      assert (PCg : d_pc dg <= d_fe dg) by (pose proof (vw_cur _ (di_wf _ DIg)); lia).
      apply PA_fr_lib.implM_prefix'.
      apply ss48_s4. apply evt_done.
      eapply (u16_stepSU48 _ F dg st5 m5 _ _); [exact AOK| exact MC5| exact DIg| exact PCg| ].
      intros m6 v1 v11 v12 v13 v14 v15 MC6 MU6 WM6 MF6 DI6 WR6 DK6.
      match type of MC6 with MemInvSUc _ _ _ _ _ _ ?cc => set (c6 := cc) in * end.
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26
                         & IB36 & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & G236 & AST6).
       
      destruct AST6 as (sa6 & SA6 & AOK6).
      destruct (astr_byte0 _ _ _ _ SA6) as (b06 & B06 & SAE6).
      pose proof MC5 as (LA5 & LBL5 & _ & _ & _ & _ & _ & HP5 & _).
      assert (SV6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (cells_size_map_C8_48 sv) as CS. rewrite LSV in CS.
        eapply (rw_cells_transport psegsUS); [exact SV5| exact MU6| exact WM6
          | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
      assert (LC6 : exists lc, rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 248 lc]).
      { eexists. eapply (rw_cells_transport psegsUS); [exact LC5| exact MU6| exact WM6
          | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
      destruct LC6 as (lc6 & LC6).
      assert (PRA34 : presSU F (winArmSU F) m3 m4).
      { eapply (PA_minv.presSU_arm F st LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | intros iv []].
        apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
        apply PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PRA56 : presSU F (winArmSU F) m5 m6).
      { eapply (PA_minv.presSU_arm F st5 LA5 LBL5 m5 m6 _ []); [exact HP5| exact AOK| exact MU6| exact WM6| | intros iv []].
        apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
        apply PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PRA6 : presSU F (winArmSU F) m m6).
      { eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG48; [exact PR2| intros q X; left; exact X]|].
        eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG48; [exact PR3| intros q X; left; exact X]|].
        eapply PA_fr_lib.presSU_trans; [exact PRA34|].
        eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG48; [exact PR5| intros q X; left; exact X]|].
        exact PRA56. }
      assert (AF6 : arm_frame d (snd (A26S.u16D dg))).
      { assert (M6 : mf (0 + 0 + 0 + 0 + 0 + 0) d (snd (A26S.u16D dg)))
          by (apply (mf_trans (0 + 0 + 0 + 0 + 0) 0 d dg _); [exact MFg| exact MF6| lia| lia]).
        apply (mf_arm_frame _ d _ M6). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
      apply PA_fr_lib.implM_prefix'.
      rewrite (ret_pc_even S48_RET_U16) by (unfold S48_RET_U16; cbn; lia).
       
      match goal with |- evt psegsUS ?QQ _ => set (Q48 := QQ) end.
      assert (XB : 0 <= U32S.u32_val c3 P3 < 2^32) by (unfold U32S.u32_val; apply SU_A11_lib.u32_valS).
      assert (DISP : forall (m' : mem)
                (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
          MemInvSUc librep hp F (snd (A26S.u16D dg)) st5 m' c6 -> mem_inv psegsUS m' ->
          rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
          (exists lc, rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 lc]) ->
          presSU F (winArmSU F) m m' -> pv <> 0 ->
          rw_cells psegsUS m' (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)] ->
          rw_cells psegsUS m' SU_SC_ASTR [CB 40001 (repeat (Z_to_bv 8 (65 mod 256)) 40000 ++ [Z_to_bv 8 0])] ->
          evt psegsUS Q48 (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7
                                   (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 x10 x11 x12 x13 x14 x15 x16 x17
                                   (wz pv) (Z_to_bv 64 (if fst (A26S.u16D dg) <? 40000 then fst (A26S.u16D dg) else 40000))
                                   (Z_to_bv 64 (U32S.u32_val c3 P3)) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 ub)
                                   x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                FR (Z_to_bv 64 S48_DISP) fc None m' (seg_rom psegsUS))).
      { exact (disp48_body F d t0 a0 a2 a5 a7 s4 sv FR fc m AOK c ROOM LSV FRM GR XK A16 ALO ARS ATR AB48 w y1 y11 y12 y13 y14 y15 A0R FOUND y21 y22 y23 CHB XVE KH4 bs st5 DK5 p A RBR BSL BSB BS0 ZA ZH MFg MF6 DI6 WR6 DK6 XB). }
      eapply (ss48_s5 _ (ac_sp F - SU_DS_FRAME) pv (A + 16) (fst (A26S.u16D dg)) b06 m6 FR fc);
        [exact A0R| pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5); unfold rblock_range in *; lia| lia| exact MEMI6| exact B06| | | |].
      +  
        intros PZ. apply evt_done.
        destruct w as [[slot e]|].
        * exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
        * cbn [GzPrintfArmS.gz_of]. cbv iota. apply implMD_ret. apply evt_done.
          unfold arm_postSU. do 31 eexists.
          split; [reflexivity|]. split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
          split; [eexists; exact MC6|]. split; [exact SV6|]. split; [exact LC6|]. split; [exact PRA6| exact AF6].
      + intros _ SZ. exfalso. pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5). unfold rblock_range in *. lia.
      +  
        intros PNZ _ B65.
        assert (CBS6 : rw_cells psegsUS m6 (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)]).
        { pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
          eapply (rw_cells_transport psegsUS); [exact CBS| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]].
          rewrite ?length_map. unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, zlength in *. lia. }
         
        assert (SCF6 : rw_cells psegsUS m6 SU_SC_ASTR [CB 40001 (repeat (Z_to_bv 8 (65 mod 256)) 40000 ++ [Z_to_bv 8 0])]).
        { destruct AOK6 as (_ & [(bz & restz & SE & BN)| SF]).
          - exfalso. destruct SAE6 as (rest6 & SE6). rewrite SE6 in SE. injection SE as E1 _. subst bz. exact (BN B65).
          - rewrite SF in SA6. exact SA6. }
        eapply DISP; [exact MC6| exact MEMI6| exact SV6| exists lc6; exact LC6| exact PRA6| exact PNZ| exact CBS6| exact SCF6].
      +  
        intros PNZ _ B65.
         
        pose proof (rw_cells_split_CB psegsUS m6 SU_SC_ASTR [] 40001 sa6 [] [40000%nat; 1%nat] SA6 sum_astr48) as SP2.
        cbn [app mk_CB_cells] in SP2.
        destruct (proj1 (Startup_kit.rw_cells_app psegsUS m6 SU_SC_ASTR [_] _) SP2) as [SLO SHI].
        assert (E40 : Z.of_nat (cells_size [CB 40000 (firstn 40000 sa6)]) = 40000) by exact (cs_40000_48 _).
        rewrite E40 in SHI.
        assert (EA : bv_unsigned (Z_to_bv 64 AddrUS.d_sc_astr) = SU_SC_ASTR) by (unfold SU_SC_ASTR; apply unsigned_lit; lia).
        assert (EN : bv_unsigned (Z_to_bv 64 40000) = 40000) by (apply unsigned_lit; lia).
        assert (EZ : Z.to_nat 40000 = 40000%nat) by exact z2n_40000_48.
         
        eapply evt_cut.
        { eapply FMSU.memset_spec; [| exact MEMI6]. rewrite EA, EN, EZ. exact SLO. }
        cbv beta. intros ms7 PO7. unfold FMSU.memset_post in PO7.
        destruct PO7 as (r0 & r1 & r2 & ra1 & ra2 & ra3 & ra4 & ra5 & ra6 & ra7 & r3 & r4 & r5 & r6 & m7
                         & -> & MU7 & WM7 & MI7 & FILL7).
        rewrite EA, EN in MU7. rewrite EA, EN, EZ in FILL7.
        rewrite (ret_pc_even S48_RET_MEMSET) by (unfold S48_RET_MEMSET; cbn; lia).
         
        assert (SHI7 : rw_cells psegsUS m7 (SU_SC_ASTR + 40000) [CB 1 (firstn 1 (skipn 40000 sa6))]).
        { eapply (rw_cells_transport psegsUS); [exact SHI| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia]. }
        destruct (skipn 40000 sa6) as [|w7 rest7] eqn:SK.
        { exfalso. destruct SA6 as [[Hwf _] _]. destruct Hwf as [Hl _]. change (length sa6 = 40001%nat) in Hl.
          pose proof (f_equal (@length _) SK) as L. rewrite length_skipn, Hl in L. vm_compute in L. discriminate L. }
        cbn [firstn] in SHI7.
        pose proof (rw_cells_CB1_C1 _ _ _ _ SHI7) as C17.
         
        eapply (ss48_s6 _ (ac_sp F - SU_DS_FRAME) w7 m7 FR fc); [exact MI7| unfold SU_SC_ASTR in C17; exact C17|].
        intros m8 NUL8 MU8 WM8 MI8.
         
        assert (FILL8 : rw_cells psegsUS m8 SU_SC_ASTR [CB 40000 (repeat (Z_to_bv 8 (65 mod 256)) 40000)]).
        { eapply (rw_cells_transport psegsUS); [exact FILL7| exact MU8| exact WM8| cbn [cells_size csize disjoint_from]; unfold SU_SC_ASTR; lia]. }
        assert (CELL8 : rw_cells psegsUS m8 SU_SC_ASTR [CB 40001 (repeat (Z_to_bv 8 (65 mod 256)) 40000 ++ [Z_to_bv 8 0])]).
        { apply (rw_cells_CB_join1 _ _ _ 40000 _ _ FILL8). rewrite n2z_40000_48.
          unfold SU_SC_ASTR. exact NUL8. }
        assert (MU68 : munch [(SU_SC_ASTR, SU_SC_ASTR + 40001)] m6 m8).
        { eapply munch_trans.
          - eapply munch_weaken; [| exact MU7]. intros x X. cbn in X |- *. split; [| exact I].
            intros [Xa Xb]. apply (proj1 X). lia.
          - eapply munch_weaken; [| exact MU8]. intros x X. cbn in X |- *. split; [| exact I].
            intros [Xa Xb]. apply (proj1 X). unfold SU_SC_ASTR in *. lia. }
        assert (WM68 : wmono psegsUS m6 m8) by (eapply wmono_trans; [exact WM7| exact WM8]).
        pose proof (MinvcAstrSU.minvc_astr_store librep hp LR_FRAME_S F _ st5 m6 m8 c6 _ AOK MC6 MU68 WM68 MI8 CELL8
                      AstrOk.astr_ok_fill) as MC8.
         
        assert (SPA : SU_SC_ASTR + 40001 <= ac_sp F - SU_DS_FRAME).
        { unfold SU_SC_ASTR, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
        assert (SV8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
        { pose proof (cells_size_map_C8_48 sv) as CS. rewrite LSV in CS.
          eapply (rw_cells_transport psegsUS); [exact SV6| exact MU68| exact WM68
            | rewrite CS; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF in *; lia]. }
        assert (LC8 : rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME) [CB 248 lc6]).
        { eapply (rw_cells_transport psegsUS); [exact LC6| exact MU68| exact WM68| cbn [cells_size csize disjoint_from]; lia]. }
        assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b ->
                        ~ (SU_SC_ASTR <= a < SU_SC_ASTR + 40001)).
        { intros b a Hb Hr.
          pose proof (RMIP.RHEAP_block_range_proof _ _ _ b HP6 (in_or_app _ _ _ (or_introl Hb))) as RR.
          destruct RR as (A0 & _ & N0 & RA & IMG). unfold SU_SC_ASTR in *. lia. }
        assert (PRA8 : presSU F (winArmSU F) m m8).
        { eapply PA_fr_lib.presSU_trans; [exact PRA6|]. exact (presSU_astr48 F _ m6 m8 KB8 SPA MU68 WM68). }
        assert (CBS8 : rw_cells psegsUS m8 (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)]).
        { assert (CBS6 : rw_cells psegsUS m6 (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)]).
          { pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
            eapply (rw_cells_transport psegsUS); [exact CBS| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]].
            rewrite ?length_map. unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, zlength in *. lia. }
          pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
          eapply (rw_cells_transport psegsUS); [exact CBS6| exact MU68| exact WM68| cbn [cells_size csize disjoint_from]].
          rewrite ?length_map. unfold SU_SC_ASTR, zlength in *. lia. }
        eapply DISP; [exact MC8| exact MI8| exact SV8| exists lc6; exact LC8| exact PRA8| exact PNZ| exact CBS8| exact CELL8].
    -  
      destruct RES5 as (-> & -> & MC5).
      set (d5 := snd (A26S.takeD 255%N d4)) in *.
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (vw_cur _ (di_wf _ DIt)); lia).
      apply PA_fr_lib.implM_prefix'.
      apply ss48_s4. apply evt_done.
      eapply (u16_stepSU48 _ F d5 st5 m5 _ _); [exact AOK| exact MC5| exact DIt| exact PC5| ].
      intros m6 v1 v11 v12 v13 v14 v15 MC6 MU6 WM6 MF6 DI6 WR6 DK6.
      match type of MC6 with MemInvSUc _ _ _ _ _ _ ?cc => set (c6 := cc) in * end.
       
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26
                         & IB36 & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & G236).
      pose proof SB6 as (_ & _ & (sa6 & SA6) & _).
      destruct (astr_byte0 _ _ _ _ SA6) as (b06 & B06 & SAE6).
      pose proof MC5 as (LA5 & LBL5 & _ & _ & _ & _ & _ & HP5 & _).
       
      assert (SV6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (cells_size_map_C8_48 sv) as CS. rewrite LSV in CS.
        eapply (rw_cells_transport psegsUS); [exact SV5| exact MU6| exact WM6
          | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
      assert (LC6 : exists lc, rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 248 lc]).
      { eexists. eapply (rw_cells_transport psegsUS); [exact LC5| exact MU6| exact WM6
          | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
      destruct LC6 as (lc6 & LC6).
       
      assert (PRA34 : presSU F (winArmSU F) m3 m4).
      { eapply (PA_minv.presSU_arm F st LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | intros iv []].
        apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
        apply PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PRA56 : presSU F (winArmSU F) m5 m6).
      { eapply (PA_minv.presSU_arm F st5 LA5 LBL5 m5 m6 _ []); [exact HP5| exact AOK| exact MU6| exact WM6| | intros iv []].
        apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
        apply PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PRA6 : presSU F (winArmSU F) m m6).
      { eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG48; [exact PR2| intros q X; left; exact X]|].
        eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG48; [exact PR3| intros q X; left; exact X]|].
        eapply PA_fr_lib.presSU_trans; [exact PRA34|].
        eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG48; [exact PR5| intros q X; left; exact X]|].
        exact PRA56. }
       
      assert (AF6 : arm_frame d (snd (A26S.u16D d5))).
      { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF3| lia| lia]).
        assert (M4 : mf (0 + 0 + 0) d d4) by (apply (mf_trans (0 + 0) 0 d d3 d4); [exact M3| exact MF4| lia| lia]).
        assert (M5 : mf (0 + 0 + 0 + 0) d d5) by (apply (mf_trans (0 + 0 + 0) 0 d d4 d5); [exact M4| exact MF5| lia| lia]).
        assert (M6 : mf (0 + 0 + 0 + 0 + 0) d (snd (A26S.u16D d5)))
          by (apply (mf_trans (0 + 0 + 0 + 0) 0 d d5 _); [exact M5| exact MF6| lia| lia]).
        apply (mf_arm_frame _ d _ M6). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
      apply PA_fr_lib.implM_prefix'.
      rewrite (ret_pc_even S48_RET_U16) by (unfold S48_RET_U16; cbn; lia).
      eapply (ss48_s5 _ (ac_sp F - SU_DS_FRAME) pv 0 (fst (A26S.u16D d5)) b06 m6 FR fc);
        [exact A0R| lia| lia| exact MEMI6| exact B06| | | |].
      + intros _. apply evt_done.
        destruct (GzPrintfArmS.gz_of w) as [[[slot hn] g]|]; cbv iota; apply implMD_ret; apply evt_done;
          unfold arm_postSU; do 31 eexists;
          (split; [reflexivity|]); (split; [exact FRM|]); (split; [unfold DSL_SKIP; lia|]);
          (split; [eexists; exact MC6|]); (split; [exact SV6|]); (split; [exact LC6|]); (split; [exact PRA6| exact AF6]).
      + intros _ _. apply evt_done.
        destruct (GzPrintfArmS.gz_of w) as [[[slot hn] g]|]; cbv iota; apply implMD_ret; apply evt_done;
          unfold arm_postSU; do 31 eexists;
          (split; [reflexivity|]); (split; [exact FRM|]); (split; [unfold DSL_SKIP; lia|]);
          (split; [eexists; exact MC6|]); (split; [exact SV6|]); (split; [exact LC6|]); (split; [exact PRA6| exact AF6]).
      + intros _ SZ. exfalso. apply SZ. reflexivity.
      + intros _ SZ. exfalso. apply SZ. reflexivity.
  Qed.

  Theorem SU_A48_proof : SU_A48.SU_A48_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold SU_A48.SU_A48_stmt. eapply arm_stmtSUxB_of0; [exact su48_core | exact BK48S | exact BKK48S].
  Qed.
End SU48.
