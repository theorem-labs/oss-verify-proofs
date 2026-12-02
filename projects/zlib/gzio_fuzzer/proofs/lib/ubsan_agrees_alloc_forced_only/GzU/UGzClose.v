(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzClose — U4, on the UBSan image ([usegs]), ported from GzP.GzCloseP — gzclose's dispatch (c1)

    gzclose: NULL gives Z_STREAM_ERROR; a handle is handed on by a tail call to gzclose_r (reading) or gzclose_w
    (writing).  Both callees by their statements, as section hypotheses: [GzR.GzReadContracts.gzclose_r_stmt] and
    [GzContracts.gzclose_w_stmt], at [usegs] and [GzPcU.gzio_pc_u].  [gzclose_ok] proves [GzContracts.gzclose_stmt];
    the UBSan code adds the handle's alignment check after the NULL test. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzClose GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section GzCloseP.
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
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.

Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hclose_r :
  gzclose_r_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis Hclose_w :
  gzclose_w_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok.
Hypothesis Hstk_r : stack_of FGzclose_r <= stack_of FGzclose.
Hypothesis Hstk_w : stack_of FGzclose_w <= stack_of FGzclose.

Lemma gz_post_mono : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St)
    (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z)) (R R' : A -> St -> mem -> word -> Prop)
    (r : A) (s' : St) (ms' : machine_state),
  (forall r s' m' a0', R r s' m' a0' -> R' r s' m' a0') ->
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' ->
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R' r s' ms'.
Proof.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms' HR Hp.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 &
                  E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  apply HR. exact H5.
Qed.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Theorem gzclose_ok :
  gzclose_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok rd_eof.
Proof.
  unfold gzclose_stmt, gz_contract, call_contract. intros f file Hroom Hmok Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [[Hf Ha0] [Hrd Hwr]] Hlo Hsp Hfc.
  subst a0. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & Lrefl & _).
  destruct f as [g|].
  - pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
    pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
    unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold gzclose.
    unfold implM. apply impl_from_evt.
    zstep. br K. zstep. zstep. ubr KA.
    zstep. rewrite sx32_wz by lia.
    zstep. zstep. zstep. brf K2.
    + (* not reading: gzclose_w *)
      zstep. apply evt_done.
      assert (Em : (g_mode g =? GZ_READ) = false).
      { apply Z.eqb_neq. unfold GZ_READ. intros E. apply K2. rewrite E. reflexivity. }
      rewrite Em. ileave.
      eapply Hclose_w; [exact Hroom| | exact Hapi| exact Henv| split; [split; [exact Hf0| reflexivity]| exact Hwr]| lia
                       | exact Hsp| exact Hfc].
      intros g' E. injection E as <-. destruct (Hmok g eq_refl) as [E|E]; [|exact E].
      exfalso. apply K2. rewrite E. reflexivity.
    + (* reading: gzclose_r *)
      apply mod64_int_eq_l in K2; [|lia|lia].
      zstep. apply evt_done.
      assert (Em : (g_mode g =? GZ_READ) = true) by (apply Z.eqb_eq; exact K2).
      rewrite Em. ileave.
      eapply implM_mono.
      { eapply (Hclose_r (Some g) file Hapi);
          [exact Henv| split; [split; [exact Hf0| reflexivity]| exact Hrd]| lia| exact Hsp| exact Hfc]. }
      intros r s' ms' Hp. eapply gz_post_mono; [| exact Hp].
      intros r' s'' m' a0' (Ea & Hrg & _ & Hn). pose proof (Hn g eq_refl K2) as E.
      split; [split; [exact Ea| rewrite E; exact I]| split; [exact Hrg| exact E]].
  - (* NULL: Z_STREAM_ERROR *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    unfold gzclose. rewrite gret_mret. apply implM_ret.
    zstep. try if_lit. zstep. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]| split; [cbn; unfold Z_STREAM_ERROR; lia| reflexivity]].
Qed.

End GzCloseP.
