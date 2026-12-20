(*         H-ubsan U4 (statement only; the MU E-walk that proves it is owed): SHIM = GzC2W/PGzwriteMgE.v up to `Theorem gzwrite_okE : gzwrite_stmtE.`, at the UBSan image (                ). *)
(*        2026-11-12 (zlib 1.4): the shim re-made from the plain 1.4 GzC2W/PGzwriteMgE of union u6 (three-way merge: the plain text's changes up to its theorem, over usegs / gzio_pc_u). *)
(** * GzC2W.PGzwriteMgE — gzwrite with lps's write answers in minigzip's image at zlib 1.4 (             S1,
      2026-11-12; a RE-WALK of        's 1.3.1 text of 2026-11-03)

    GzC2W.PGzwriteMg's 1.4 walk (gzwrite at 0x16e0c; S2's re-walk of 2026-11-12) for [gzwrite_stmtE], the
    [GzR.GzWriteApiE] form ([wpre] handle, [rapiE] result), with gz_write at [GzContractsE.gz_write_stmtE] (1.4 text
    with its seek line).  The E arms follow gzio's GzC2W/PGzPutsE at 1.4 (g-residue, 2026-11-07; gzputs's entry is
    the same code):
    - a failed write's handle (wpre's right side: err set, [werr], again 0) is refused at the entry tests, before any
      frame, unchanged: an error result;
    - gz_write's result is anywhere in [0, len] at 1.4; a short result with again 0 is 0 (gz_write_stmtE): an error
      result ([werr] from gz_write's error side and its seek line); a short result with size 0 (gz_write's own
      gz_init failed) leaves the API invariant, so it is a live result;
    - every other result is live ([rapiG], api_okG from the handle's write facts by [C2WKitE.api_ofG_w]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require Import GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require Import C2WErr14 C2WKitE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC2W Require Import PGzwriteMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** On a writing handle [api_okG] gives [api_ok] (their read clauses are void; gzio's PGzPutsE.ps_api_ok_of_G). *)
Lemma gw_api_ok_of_G : forall {ptr DS IS : Type} (g : gzst ptr DS IS),
  g_mode g = GZ_WRITE -> api_okG (Some g) -> api_ok (Some g).
Proof.
  intros ptr DS IS g Hm H g' E. destruct (H g' E) as (Hs & Hw & _). injection E as <-.
  split; [exact Hs|]. split; [exact Hw|]. intros Hr. exfalso. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr.
  discriminate.
Qed.

Section GWE.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable stk_gzwrite : Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
(**       lps refuses an n-byte write on fd ([GzCalleesE.wr_refused]). *)
Variable wr_refused : St -> Z -> Z -> Prop.
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
(* zlib 1.4: the entry gz_error(state, Z_OK, NULL), and the stream state and the fd's write permission across it *)
Hypothesis Hzrd_keep : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law usegs addr zri iblocks.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis ERR : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.
Hypothesis Hwrite : gz_write_stmtE usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis Hstk_write : 32 + stack_of FGz_write <= stk_gzwrite.
Hypothesis Hstk_err : 32 + stack_of FGz_error <= stk_gzwrite.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.

Local Notation gzf' := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned' := (owned dblocks iblocks).
Local Notation wpre' := (wpre usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapiE' := (rapiE usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks wr_refused).
Local Notation wfin_rel' := (wfin_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** Back from a callee called at the 32-byte frame's sp (PGzwriteMg.pw_call_step, restated in this section). *)
Lemma pw_call_step' : forall c s s' s'' (m0 m m' : mem) (sp : word) (ra s0 s1 s2 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -32)) [] ->
  rw_cells usegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  frame c s s'' m0 m' sp []
  /\ rw_cells usegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s2. intros Hfr Hfr' FR Hab Esp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** gzwrite(file, buf, len) for [len] below 2^31, [GzWriteApiE.gzputs_stmtE]'s form: the handle at [wpre], the [len]
    bytes [bs] readable at [Bf] in the caller's frame; the result at [rapiE]. *)
Definition gzwrite_stmtE : Prop :=
  forall (f : option G) (file Bf len : Z) (bs : list Z),
  0 <= len < 2 ^ 31 -> zlen bs = len -> Forall (fun c => 0 <= c < 256) bs -> gz_room f len ->
  call_contract usegs env frame gzwrite_pc_u stk_gzwrite (owned' f) (gzwrite gops gfuel f bs len) [] []
    (fun r => owned' (fst r))
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       wpre' s m file f /\ a0 = wz file /\ bytes_at usegs m Bf (gz_bytes bs) /\ a1 = wz Bf /\ a2 = wz len
       /\ bv_unsigned sp <= Bf /\ wr_okf wr_ok s f /\ 0 < Bf /\ Bf + len < 2 ^ 63)
    (rapiE' f len file).

End GWE.
