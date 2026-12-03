(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog MI_Kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit UHarnessEpi UHarnessPro
  UHarnessTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require UHarnessCase11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UBridgesF UStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UMuslSeal.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUD Require Import UDrvGzDefs.
Import ITree.Exc.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* Stack cells (GzInst/GzMem's, at usegs, for UHarnessDefs' vla_ok)          *)
(* ------------------------------------------------------------------------- *)

Lemma vla_bytes_length_u : forall v J, length (vla_bytes v J) = length (vla_bytes v []).
Proof. intros v J. unfold vla_bytes. rewrite !length_app, !length_firstn, !length_app, !repeat_length. lia. Qed.

Lemma vla_bytes_skipn_u : forall v J, vla_bytes v (skipn (length (v_copy v)) (vla_bytes v J)) = vla_bytes v J.
Proof.
  intros v J. unfold vla_bytes.
  set (c := length (v_copy v)). set (n := Z.to_nat (v_size v - 1)). set (T := if 1 <=? v_size v then [0] else []).
  destruct (Nat.le_gt_cases c n) as [Hc|Hc].
  - rewrite (firstn_app n (v_copy v) (J ++ repeat 0 n)). fold c. rewrite (firstn_all2 (v_copy v)) by lia.
    rewrite <- app_assoc, skipn_app. fold c. rewrite skipn_all2 by lia. rewrite Nat.sub_diag, skipn_O. cbn [app].
    rewrite (firstn_app n (v_copy v)). fold c. rewrite (firstn_all2 (v_copy v)) by lia.
    assert (Ef : firstn (n - c) ((firstn (n - c) (J ++ repeat 0 n) ++ T) ++ repeat 0 n) = firstn (n - c) (J ++ repeat 0 n)).
    { rewrite <- app_assoc, firstn_app, firstn_firstn, length_firstn, length_app, repeat_length.
      replace (Init.Nat.min (n - c) (n - c)) with (n - c)%nat by lia.
      replace (n - c - Init.Nat.min (n - c) (length J + n))%nat with 0%nat by lia. cbn [firstn]. apply app_nil_r. }
    rewrite Ef, <- app_assoc. reflexivity.
  - rewrite !(firstn_app n (v_copy v)). fold c. replace (n - c)%nat with 0%nat by lia. cbn [firstn].
    rewrite !app_nil_r. reflexivity.
Qed.

Lemma cell_okb_vla_u : forall v J, Forall (fun c => 0 <= c < 256) (vla_bytes v J) -> cell_okb v (vla_bytes v J) = true.
Proof.
  intros v J Hb. unfold cell_okb.
  destruct (list_eq_dec Z.eq_dec (vla_bytes v J) (vla_bytes v (skipn (length (v_copy v)) (vla_bytes v J)))) as [_|NE].
  - apply forallb_forall. intros x Hx. rewrite Forall_forall in Hb. specialize (Hb x Hx).
    unfold is_byte. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
  - exfalso. apply NE. symmetry. apply vla_bytes_skipn_u.
Qed.

Lemma map_byte_of_id_u : forall bs, Forall (fun c => 0 <= c < 256) bs -> map byte_of bs = bs.
Proof.
  induction bs as [|b bs IH]; intros H; [reflexivity|]. inversion H as [|? ? Hb Hbs]; subst.
  cbn [map]. unfold byte_of. rewrite Z.mod_small by lia. f_equal. exact (IH Hbs).
Qed.

Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.

Local Notation gops := (ggops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).

(** U8's [VLA_OPEN] at the instance. *)
Lemma u_vla_open_spec : forall B i (k : list Z -> M GSt B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open ghops i) k) s Q ms.
Proof.
  intros B i k s Q ms A bs _ Hv Hk. cbn [gbind ggops gzops h_vla_open ghops hzops]. unfold g_vla_open.
  destruct i as [v|v|sz]; cbn [vla_ok] in Hv; destruct Hv as [Hv Hb].
  - eapply implM_bind with (Q1 := fun r s' ms' => r = bs /\ s' = s /\ ms' = ms).
    + apply (implM_pick usegs _ (fun J => mret (if cell_okb v J then J else vla_bytes v [])) s _ ms bs).
      destruct Hv as (J & ->). rewrite fit_id by (rewrite (vla_bytes_length_u v J); lia). cbv beta.
      rewrite cell_okb_vla_u by exact Hb. apply implM_ret. apply evt_done. split; [reflexivity| split; reflexivity].
    + intros r s' ms' (-> & -> & ->). exact Hk.
  - subst bs. exact Hk.
  - eapply implM_bind with (Q1 := fun r s' ms' => r = bs /\ s' = s /\ ms' = ms).
    + apply (implM_pick usegs sz (fun J => mret (map byte_of J)) s _ ms bs).
      rewrite fit_id by (unfold zlen in Hv; lia). rewrite map_byte_of_id_u by exact Hb.
      apply implM_ret. apply evt_done. split; [reflexivity| split; reflexivity].
    + intros r s' ms' (-> & -> & ->). exact Hk.
Qed.

(** U8's [VLA_CLOSE] at the instance. *)
Lemma u_vla_close_spec : forall B (k : unit -> M GSt B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close ghops) k) s Q ms.
Proof. intros B k s Q ms H. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* The harness's contract at the instance                                    *)
(* ------------------------------------------------------------------------- *)

(** The leaf callees' stack budgets (UStackTable's parameters). *)
Variable cs : gz_callee -> Z.
Variable xs : gz_xcallee -> Z.
(** The gz layer's stream relations and footprints at the instance. *)
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).

Local Notation stack_of := (gzio_stack_of_u cs xs).
Local Notation GZS := (gzio_gz_stack_u cs xs).

(** What the harness's contract still rests on at the U instance, in one place. *)
Record gz_machine_obligations_u : Prop := {
  ob_gzopen : gzopen_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                genv gframe;
  ob_gzclose : gzclose_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                 iblocks genv gframe wr_ok rd_eof;
  ob_zrd_keep : zrd_keep_law usegs gaddr zrd dblocks;
  ob_zri_keep : zri_keep_law usegs gaddr zri iblocks;
  ob_gztell : gztell_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                genv gframe;
  ob_gzeof : gzeof_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
               genv gframe;
  ob_gzoffset : gzoffset_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe;
  ob_gzclearerr : gzclearerr_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                    iblocks genv gframe;
  ob_gzrewind : gzrewind_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe;
  ob_gzflush : gzflush_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                 iblocks genv gframe wr_ok;
  ob_gzputc : gzputc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe wr_ok;
  ob_gzsetparams : gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout
                     dblocks iblocks genv gframe wr_ok;
  ob_gzputs : gzputs_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe wr_ok;
  ob_gzfwrite : gzfwrite_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe wr_ok;
  ob_gzbuffer : gzbuffer_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe;
  ob_gzseek : gzseek_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                genv gframe;
  ob_gzerror : gzerror_stmt usegs gops gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                 genv gframe (UGzLeaf.aclient gclient);
  ob_gzgetc : gzgetc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe rd_eof;
  ob_gzgetc_ : gzgetc__stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                 iblocks genv gframe rd_eof;
  ob_gzdirect : gzdirect_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe rd_eof;
  ob_gzungetc : gzungetc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe rd_eof;
  ob_gzread : gzread_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe gclient rd_eof;
  ob_gzgets : gzgets_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe gclient rd_eof;
  ob_gzfread : gzfread_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                 iblocks genv gframe gclient rd_eof;
  ob_gzprintf : gzprintf_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe wr_ok;
  (** Case 11's five texts, and the static "%f" and "%c" (U6's printf model). *)
  ob_pfs : UHarnessCase11.pf_some gops;
  ob_fmtf : fmt_at usegs 67572 FMT_F;
  ob_fmtc : fmt_at usegs 67576 FMT_C }.

Hypothesis OB : gz_machine_obligations_u.

Theorem fuzz_one_gz_ok_u :
  fuzz_one_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel
    GZS.
Proof.
  intros until Data. intros ENV LO AL FRM A0 A1 DATA DRNG CLI DPOS DLO DLEN.
  destruct OB.
  pose proof (gzio_STK_u cs xs) as STK. pose proof g_env_laws as LAWS.
  pose proof g_cframe as L_cframe. pose proof g_fclient as L_fclient. pose proof g_cmono as L_cmono.
  pose proof g_csub as L_csub. pose proof g_fdrop_env as L_fdrop.
  pose proof (gzops_bind strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end)
    as GBIND.
  pose proof (gzops_ret strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end)
    as GRET.
  pose proof u_vla_open_spec as VLA_OPEN. pose proof u_vla_close_spec as VLA_CLOSE.
  pose proof g_rd_env as L_rd_env. pose proof g_wr_env as L_wr_env.
  pose proof (br_MKSTEMP strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end)
    as MKSTEMP.
  pose proof (br_CLOSE strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end)
    as CLOSE.
  pose proof (br_REMOVE strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
                emit_out) as REMOVE.
  pose proof UMuslSeal.memset_z as MEMSET.
  eapply fuzz_one_ok with (mk_stk := 112) (cl_stk := 32) (wr_ok := wr_ok) (rd_eof := rd_eof) (stack_of := stack_of);
    first [eassumption | lia].
Qed.

End WithCeiling.
