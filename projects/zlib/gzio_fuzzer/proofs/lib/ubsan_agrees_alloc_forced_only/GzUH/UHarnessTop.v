(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit UHarnessEpi UHarnessLoop
  UHarnessCases UHarnessPro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require UHarnessCase11.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Top.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
(** GzH/HarnessPro's five extra laws. *)
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** A stack cell's bytes come in through [h_vla_open]. *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
(** The handle survives writes that keep its blocks. *)
Hypothesis ZRDK : zrd_keep_law usegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law usegs addr zri iblocks.
(** The temp file's fd facts, read off any env. *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

(** musl's calls at U (U7's items). *)
Variables (mk_stk cl_stk : Z).
Hypothesis MK_STK : 0 <= mk_stk <= 65536.
Hypothesis CL_STK : 0 <= cl_stk <= 65536.
Hypothesis MKSTEMP : forall (T : Z) (slack : list byte),
  call_contract usegs env frame mkstemp_entry_u mk_stk [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    [(T, T + 12)] [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz T /\ client c s sp T 12 /\ bv_unsigned sp <= T
       /\ rw_cells usegs m T [CB 12 (gz_bytes TPL0)]
       /\ bytes_at usegs m (T + 12) slack /\ ((- (T + 12)) mod 8 <= Z.of_nat (length slack))%Z)
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells usegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).
Hypothesis CLOSE : forall (O : list (ptr * Z)) (fd : Z),
  (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract usegs env frame close_entry_u cl_stk O (c_close gops fd) [] [] (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd) (fun _ _ _ _ => True).
Hypothesis REMOVE : forall (O : list (ptr * Z)) (P : Z),
  call_contract usegs env frame remove_entry_u 32 O (remove_path gops hops GZIO_NAME) [] [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at usegs m P (gz_bytes (GZIO_NAME ++ [0])))
    (fun _ _ _ _ => True).
Hypothesis MEMSET : memset_z_stmt.

(** The gz layer's API at U. *)
Hypothesis GZOPEN : gzopen_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame.
Hypothesis GZCLOSE : gzclose_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok rd_eof.
Hypothesis GZTELL : gztell_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
Hypothesis GZEOF : gzeof_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame.
Hypothesis GZOFFSET : gzoffset_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZCLEARERR : gzclearerr_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame.
Hypothesis GZREWIND : gzrewind_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZFLUSH : gzflush_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok.
Hypothesis GZPUTC : gzputc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis GZSETPARAMS : gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                           dblocks iblocks env frame wr_ok.
Hypothesis GZPUTS : gzputs_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis GZFWRITE : gzfwrite_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame wr_ok.
Hypothesis GZBUFFER : gzbuffer_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZSEEK : gzseek_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
Hypothesis GZERROR : gzerror_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame (UGzLeaf.aclient client).
Hypothesis GZGETC : gzgetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame rd_eof.
Hypothesis GZGETC_ : gzgetc__stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame rd_eof.
Hypothesis GZDIRECT : gzdirect_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame rd_eof.
Hypothesis GZUNGETC : gzungetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame rd_eof.
Hypothesis GZREAD : gzread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame client rd_eof.
Hypothesis GZGETS : gzgets_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame client rd_eof.
Hypothesis GZFREAD : gzfread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame client rd_eof.
Hypothesis GZPRINTF : gzprintf_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame wr_ok.
(** Case 11's five texts, and the static "%f" and "%c" (U6's printf model). *)
Hypothesis PFS : UHarnessCase11.pf_some gops.
Hypothesis FMTF : fmt_at usegs 67572 FMT_F.
Hypothesis FMTC : fmt_at usegs 67576 FMT_C.

Theorem fuzz_one_ok : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                              t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (d : list Z) (Data : Z),
  env c s m [] sp tp lo ->
  (lo + GZ_STACK + 131072 <= bv_unsigned sp)%Z -> (bv_unsigned sp mod 16 = 0)%Z -> frm0 fc ->
  a0 = wz Data -> a1 = wz (zlen d) ->
  bytes_at usegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> client c s sp Data (zlen d) ->
  0 < Data -> Data + zlen d <= lo -> zlen d < 2 ^ 31 ->
  implM usegs (fuzz_one_p gops hops gfuel d) s
    (hpost env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz harness_entry) fc None m (seg_rom usegs)).
Proof.
  intros until Data. intros ENV LO AL FRM A0 A1 DATA DRNG CLI DPOS DLO DLEN.
  pose proof (STK FGzopen) as GZS0.
  eapply fuzz_one_pro with (mk_stk := mk_stk) (cl_stk := cl_stk); try eassumption.
  intros until cb. intros.
  eapply after_proof; try eassumption.
  all: first [ lia
             | eapply epi_holds with (wr_ok := wr_ok) (rd_eof := rd_eof); eassumption
             | intros; eapply epi with (wr_ok := wr_ok) (rd_eof := rd_eof); eassumption
             | intros ? ?; eapply cases_all_pf with (wr_ok := wr_ok) (rd_eof := rd_eof); eassumption ].
Qed.

End Top.
