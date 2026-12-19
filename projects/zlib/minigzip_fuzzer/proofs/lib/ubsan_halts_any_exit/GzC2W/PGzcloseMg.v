(** * GzC2W.PGzcloseMg — gzclose's dispatch in minigzip's image (       , minigzip S1, 2026-11-03)

    gzclose (0x1e498 in the 0003 candidate, 9 words, the same code as gzio's 0x232a8): NULL returns
    Z_STREAM_ERROR; otherwise it reads state->mode and tail-jumps to gzclose_r (0x1ead4) for GZ_READ, else to
    gzclose_w (0x174c8).  [gzclose_dispatch] proves gzclose's contract from the two callees' contracts, for any
    precondition [P] read off (client, state, memory, sp, a0) that gives the handle at [file], and any post [R]
    both callees give.  So either statement family (GzContracts' gzclose_stmt from gzclose_r_stmt and
    gzclose_w_stmt, or GzR's G forms) follows by choosing [P] and [R]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRead GzClose GzRel GzFrame GzContracts
  GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import PGzPrintf.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section GC.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis Hlaws : env_laws psegs addr env frame client.

Local Notation gzc := (gz_contract psegs gzio_pc stack_of dblocks iblocks env frame).
Local Notation atf := (at_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Theorem gzclose_dispatch :
  forall (f : option G) (file : Z) (P : Cl -> St -> mem -> word -> word -> Prop)
         (R : option G * Z -> St -> mem -> word -> Prop),
  (forall c s m sp a0, P c s m sp a0 -> atf f file s m a0) ->
  (f = None -> forall s m, R (None, Z_STREAM_ERROR) s m (gzw Z_STREAM_ERROR)) ->
  (forall g, f = Some g -> g_mode g = GZ_READ ->
     gzc FGzclose_r f (gzclose_r gops f) [] fst (fun c s m sp a0 _ _ _ _ _ _ _ => P c s m sp a0) R) ->
  (forall g, f = Some g -> g_mode g <> GZ_READ ->
     gzc FGzclose_w f (gzclose_w gops gfuel f) [] fst (fun c s m sp a0 _ _ _ _ _ _ _ => P c s m sp a0) R) ->
  stack_of FGzclose_r <= stack_of FGzclose -> stack_of FGzclose_w <= stack_of FGzclose ->
  gzc FGzclose f (gzclose gops gfuel f) [] fst (fun c s m sp a0 _ _ _ _ _ _ _ => P c s m sp a0) R.
Proof.
  intros f file P R HP Hnull Hr Hw Hsr Hsw.
  unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv HPre Hlo Hsp Hfc.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (HP _ _ _ _ _ HPre) as [Hf Ha0]. subst a0.
  unfold gzio_pc.
  unfold implM. apply impl_from_evt.
  destruct f as [g|].
  2:{ (* NULL: Z_STREAM_ERROR *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. first [if_lit | br K].
    do 2 zstep. ileave.
    unfold gzclose. rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    replace (Z_to_bv 64 (-2)) with (gzw Z_STREAM_ERROR) by (rewrite gzw_wz; reflexivity).
    exact (Hnull eq_refl s m). }
  (* a handle: its mode *)
  destruct (proj2 Hf g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof Hf as Hfc0. destruct Hfc0 as [[Hfile Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  clear Hzs Hfields Hmem Hz.
  unfold gz_head in Hhead.
  zstep. br K0.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  - (* not GZ_READ: gzclose_w *)
    assert (Hm : g_mode g <> GZ_READ).
    { intros E. apply K1. rewrite E. reflexivity. }
    zstep. ileave.
    unfold gzclose. replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm).
    pose proof (Hw g eq_refl Hm) as HW. unfold gz_contract, call_contract in HW. cbn [gzio_pc] in HW.
    eapply HW; [exact Henv | exact HPre | lia | exact Hsp | exact Hfc].
  - (* GZ_READ: gzclose_r *)
    assert (Hm : g_mode g = GZ_READ).
    { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
      unfold GZ_READ. apply (mod64_int_eq_l _ _ K1); lia. }
    zstep. ileave.
    unfold gzclose. rewrite Hm, Z.eqb_refl.
    pose proof (Hr g eq_refl Hm) as HR. unfold gz_contract, call_contract in HR. cbn [gzio_pc] in HR.
    eapply HR; [exact Henv | exact HPre | lia | exact Hsp | exact Hfc].
Qed.

End GC.
