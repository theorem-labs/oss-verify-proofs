(*        2026-11-12 (minigzip at zlib 1.4): REWRITTEN.         's 1.3.1 text (md5
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
   c23a472868ec72a09d3c526e6c56d210, 2,781 lines) proved GzReadContractsGN.gz_decomp_stmtGN / GrN on 1.3.1's code in
   one text, each destination walked whole.  At zlib 1.4 the walk is GzR/PDecompGS.v (what both destinations share:
   the statement, the context class, the relation lemmas, the run core), GzR/PDecompGO.v ([out]) and
   GzR/PDecompGU.v (the caller's buffer); this text keeps the old name and holds the theorem a harness applies.
   The statement is 1.4's ([PDecompGS.gz_decomp_stmt14]; the three changes against gz_decomp_stmtGrN are told
   there), so the old theorem names gz_decomp_okGN / gz_decomp_okGrN are gone with their statements. *)
(** MgU copy at zlib 1.4 (      , 2026-11-12): the plain 1.4 text of union u6 (below) over [usegs], minigzip's
    UBSan image MU, with the MgU copies of its GzR imports and MU's pcs. *)

(** * GzR.PDecompG — gz_decomp's contract on a GZP of any content, plain image, zlib 1.4: both destinations

    - [gz_decomp_ok14]: [PDecompGS.gz_decomp_stmtG14] at a context given as the class [PDecompGS.DCtx];
    - [gz_decomp_okG14]: the same from the context's pieces one by one (the model's operations and their monad
      laws, the stack premises of 1.4's 96-byte frame, the relation's parameters, the environment laws, the
      callees' contracts: gz_error, gz_avail in its d form, inflate in its N form, and the three client laws):
      [PDecompGS.gz_decomp_stmt14] on the plain image;
    - [gz_decomp_okG14_half]: one destination's half of it. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsG GzReadContractsGN GzReadCallsG PDecompGS
  PDecompGO PDecompGU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(** Both destinations, at the walk's context. *)
Theorem gz_decomp_ok14 : forall {St ptr DS IS Cl : Type} {X : @DCtx St ptr DS IS Cl}, gz_decomp_stmtG14.
Proof. intros St ptr DS IS Cl X. exact (decomp_body14_stmt gz_decomp_ok14_true gz_decomp_ok14_false). Qed.

Section DecompTop.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable inflate_stack : Z.
(** 1.4's gz_decomp keeps ra and s0 .. s9: a 96-byte frame. *)
Hypothesis Hsd96 : 96 <= stack_of FGz_decomp.
Hypothesis Hsa : 96 + stack_of FGz_avail <= stack_of FGz_decomp.
Hypothesis Hsi : 96 + inflate_stack <= stack_of FGz_decomp.
Hypothesis Hsg : 96 + stack_of FGz_error <= stack_of FGz_decomp.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_file : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
(** MU (      , 2026-11-12; as the 1.3.1 MgU walks): the state block is owned, so 16-aligned (UBSan checks gz_decomp's
    state pointer); [PDecompGS.DCtx] carries it as [LALIGN]. *)
Hypothesis LALIGN : law_owned_align addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis GZERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
(** A call keeps the fd reading its file. *)
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_file s fd -> rd_file s' fd.
(** gz_avail as gz_decomp calls it (next_out / avail_out as cells). *)
Hypothesis AVAIL :
  gz_avail_stmtGd usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_file.
(** inflate by its N form. *)
Hypothesis INFLN : inflate_specN usegs gops inflate_stack addr zri i_tin i_tout iblocks env frame client.
(** The caller's buffer across calls, below gz_decomp's frame, and each slice of it. *)
Hypothesis CLAWS : client_laws env frame client.
Hypothesis CLSP : law_client_sp client.
Hypothesis CLSUB : forall c s sp E n E' n', client c s sp E n -> E <= E' -> 0 <= n' -> E' + n' <= E + n ->
  client c s sp E' n'.

(** gz_decomp's contract at zlib 1.4 on the plain image, both destinations. *)
Theorem gz_decomp_okG14 :
  gz_decomp_stmt14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_file.
Proof.
  exact (@gz_decomp_ok14 St ptr DS IS Cl
           (@Build_DCtx St ptr DS IS Cl gops gret_mret gbind_mbind gunr_munr gfuel stack_of inflate_stack Hsd96 Hsa Hsi
              Hsg addr zrd zri
              d_tin d_tout i_tin i_tout dblocks iblocks env frame client rd_file LAWS law_img law_below LALIGN zrd_frame
              zri_frame zrd_keeps zri_keeps GZERR rd_frame AVAIL INFLN CLAWS CLSP CLSUB)).
Qed.

(** One destination's half (user = false: gz_fetch's call; user = true: gz_read's direct arm). *)
Theorem gz_decomp_okG14_half : forall user : bool,
  gz_decomp_half14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_file user.
Proof. intros user g file Bo. exact (gz_decomp_okG14 g file Bo user). Qed.

End DecompTop.
