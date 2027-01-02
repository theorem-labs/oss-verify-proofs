(** * MgU.GzC2W.PGzcloseMg — gzclose's dispatch in minigzip's UBSan image MU (       , H-ubsan U5 (a) (ii),
      2026-11-04; the plain walk is        's GzC2W/PGzcloseMg)

    UBSan's gzclose (0x205e8, 12 words) is the plain one (0x1e498, 9 words) plus one check site: after the NULL test it
    checks the state pointer 8-aligned (`andi a1, a0, 7; bnez a1, unimp`).  The trap is never reached: the state block
    is owned, and owned blocks are 16-aligned ([law_owned_align], here [Halign]).  Then it reads state->mode and
    tail-jumps to gzclose_r (0x20c64) for GZ_READ, else to gzclose_w (0x17844).  [gzclose_dispatch] is the plain
    statement at [usegs] and at MU's pc table ([gzio_pc_u]), with [Halign] added.  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRead GzClose GzRel GzFrame GzContracts
  GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC2W Require Import PGzwriteMg.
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
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Halign : law_owned_align addr env.

Local Notation gzc := (gz_contract usegs gzio_pc_u stack_of dblocks iblocks env frame).
Local Notation atf := (at_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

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
  pose proof (Halign _ _ _ _ _ _ _ Henv) as HA.
  pose proof (HP _ _ _ _ _ HPre) as [Hf Ha0]. subst a0.
  unfold gzio_pc_u.
  unfold implM. apply impl_from_evt.
  destruct f as [g|].
  2:{ (* NULL: Z_STREAM_ERROR *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. first [if_lit | br K].
    do 2 zstep. ileave_u.
    unfold gzclose. rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    replace (Z_to_bv 64 (-2)) with (gzw Z_STREAM_ERROR) by (rewrite gzw_wz; reflexivity).
    exact (Hnull eq_refl s m). }
  (* a handle: its alignment, then its mode *)
  destruct (proj2 Hf g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof Hf as Hfc0. destruct Hfc0 as [[Hfile Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  clear Hzs Hfields Hmem Hz.
  unfold gz_head in Hhead.
  (* the alignment check never fires: the state block is owned, hence 16-aligned *)
  cbn [owned gz_allocs fp_of map] in HA. apply Forall_inv in HA. cbn [fst snd] in HA.
  assert (HA7 : Z.land file 7 = 0) by (apply land7_of_mod16; rewrite Hfile; exact HA).
  zstep. br K0.
  zstep. rewrite HA7. zstep. first [if_lit | br KA].
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  - (* not GZ_READ: gzclose_w *)
    assert (Hm : g_mode g <> GZ_READ).
    { intros E. apply K1. rewrite E. reflexivity. }
    zstep. ileave_u.
    unfold gzclose. replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm).
    pose proof (Hw g eq_refl Hm) as HW. unfold gz_contract, call_contract in HW. cbn [gzio_pc_u] in HW.
    eapply HW; [exact Henv | exact HPre | lia | exact Hsp | exact Hfc].
  - (* GZ_READ: gzclose_r *)
    assert (Hm : g_mode g = GZ_READ).
    { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
      unfold GZ_READ. apply (mod64_int_eq_l _ _ K1); lia. }
    zstep. ileave_u.
    unfold gzclose. rewrite Hm, Z.eqb_refl.
    pose proof (Hr g eq_refl Hm) as HR. unfold gz_contract, call_contract in HR. cbn [gzio_pc_u] in HR.
    eapply HR; [exact Henv | exact HPre | lia | exact Hsp | exact Hfc].
Qed.

End GC.
