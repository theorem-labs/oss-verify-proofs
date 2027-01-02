(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzOffset — U4, on the UBSan image ([usegs]), ported from GzP.GzOffsetP — gzoffset on gzio_fuzzer's image (c1)

    gzoffset (0x177a0, gzoffset64 under its z_off_t name): for a reading or writing handle,
    lseek(fd, 0, SEEK_CUR), less avail_in when reading; -1 for NULL, another mode or a failed lseek.
    The handle is carried across lseek by [GzKeep.gzf_keeps] (so the statement takes [api_ok]); lseek by [GzOpenP.lseek_cspec].  [gzoffset_ok] proves [GzContracts.gzoffset_stmt]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzLibP GzOpenP GzKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGzKeep UGzLibP UCallees.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section GzOffset.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law usegs addr zri iblocks.
Hypothesis Hlseek : lseek_cspec gops cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_lseek : 16 + cstack_of CLseek <= stack_of FGzoffset.

Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation res_same := (res_same usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM usegs c s (fun a s' ms' => implM usegs (k a) s' Q ms') ms -> implM usegs (gbind gops c k) s Q ms.
Proof.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** The epilogue at 0x1780c: ra and s0 back, the frame popped, the return. *)
Lemma of_exit : forall (f : option G) (file r : Z) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  env c st1 m1 (owned f) (wz (bv_unsigned sp + -16)) tp lo -> frame c s st1 m m1 sp [] ->
  rw_cells usegs m1 (bv_unsigned sp + -16) [C8 s0o; C8 rao] ->
  res_same f file r st1 m1 a0 ->
  frm0 fc -> lo + 16 <= bv_unsigned sp ->
  evt usegs (gz_post usegs env frame rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun _ => owned f) (res_same f file) r st1)
    (MS (mkR ra (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17e84) fc None m1 (seg_rom usegs)).
Proof.
  intros f file r O0 rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 s0 a0 a1 a2
         a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Henv0 Henv1 Hfr1 FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 16) with 16 in Hsfr.
  replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv1.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split; [eapply (Lpop c st1 m1 _ sp _ tp lo s m O0 Kenv1 Henv0); [rewrite Hs16; lia| rewrite Hs16; exact Ksfr]|].
  split; [exact Hfr1|]. split; [apply keeps_nil| exact KR].
Qed.

Lemma of_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** The saved registers (above the callee's stack pointer) across a call. *)
Lemma of_fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells usegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells usegs m2 a cs.
Proof.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree usegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

(** Stores below the stack pointer leave what the gz layer owns alone. *)
Lemma of_stk_keeps : forall c s m m1 O sp tp lo, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m1 ->
  wmono usegs m m1 -> keeps usegs (fp_of addr O) m m1.
Proof.
  intros c s m m1 O sp tp lo He MU WM. pose proof Hlaws as (_ & _ & Lssep & _).
  pose proof (Lssep _ _ _ _ _ _ _ He) as Hs. apply (disj_all_keeps usegs _ _ m m1 MU WM).
  unfold disj_all. refine (Forall_impl _ _ Hs). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
  split; [lia| exact I].
Qed.

Theorem gzoffset_ok :
  gzoffset_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof.
  unfold gzoffset_stmt, gz_contract, call_contract. intros f file Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  subst a0.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & Lown & Lpush & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  pose proof (Hcstk CLseek) as HcL.
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
  assert (Hsp16 : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0).
  { rewrite Hs16. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gzio_pc_u, gzoffset, gzoffset64.
  unfold implM. apply impl_from_evt.
  carve_frame 16%nat Hst.
  zstep. zstep. zstep.
  lazymatch goal with Hm : mem_inv usegs ?m1, MU : munch _ m ?m1, WM : wmono usegs m ?m1 |- _ =>
    pose proof (Lpush c s m m1 (owned f) sp (wz (bv_unsigned sp + -16)) tp lo Henv ltac:(rewrite Hs16; lia)
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                  WM Hm) as Henv1;
    pose proof (of_stk_keeps c s m m1 (owned f) sp tp lo Henv MU WM) as Hk1;
    pose proof (Lown c s m m1 (owned f) sp tp lo Henv
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                  WM Hm) as [_ Hfr1];
    rename m1 into m1'
  end.
  unfold keep in Kf.
  destruct f as [g|].
  - (* a handle *)
    pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1' file g Kf
                  (proj1 (Hapi g eq_refl)) Hk1) as Hf1.
    clear Kf Hk1 MU WM.
    pose proof Hf1 as Hf1'. destruct Hf1' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
    unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold zs_head in Hzs. subst file.
    pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
    zstep. zstep. zstep. br K. zstep. zstep. ubr KA.
    zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
    2: zstep; zstep; zstep; brf K3.
    2: { (* neither reading nor writing: -1 *)
      apply evt_done. ileave. unfold not_rw.
      replace (g_mode g =? GZ_READ) with false
        by (symmetry; apply Z.eqb_neq; unfold GZ_READ; intros E; apply K3; rewrite E; reflexivity).
      replace (g_mode g =? GZ_WRITE) with false
        by (symmetry; apply Z.eqb_neq; unfold GZ_WRITE; intros E; apply K2; rewrite E; reflexivity).
      cbv iota. apply implM_gret.
      eapply (of_exit (Some g) _ (-1)); [exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| lia].
      split; [rewrite gzw_wz; reflexivity| split; [lia| exact Hf1]]. }
    (* reading or writing, 0x177d4: lseek(fd, 0, SEEK_CUR) *)
    all: assert (Hrw : not_rw g = false)
           by (unfold not_rw; apply negb_false_iff, orb_true_iff;
               first [left; apply Z.eqb_eq; apply mod64_int_eq_l in K3; [exact K3| lia| lia]
                     | right; apply Z.eqb_eq; apply mod64_int_eq_l in K2; [exact K2| lia| lia]]).
    all: zstep; rewrite sx32_wz by lia; zstep; zstep; zstep.
    all: apply evt_done; ileave; rewrite Hrw; cbv iota.
    all: apply implM_gbind; eapply implM_mono;
         [ eapply (Hlseek (owned (Some g)) (g_fd g) 0 SEEK_CUR ltac:(unfold in_int; lia) ltac:(unfold SEEK_CUR; lia)
                     ltac:(lia));
           [ exact Henv1
           | split; [rewrite gzw_wz; reflexivity|]; split; [rewrite gzw_wz; reflexivity| reflexivity]
           | rewrite Hs16; lia| exact Hsp16| exact Hfc ]
         | ].
    all: intros r st2 ms2 Hpost.
    all: destruct Hpost as (y0 & y1 & y2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & F2 & fc2 & m2 &
                            Ems & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
    all: subst ms2.
    all: replace (ret_pc (wz 97872)) with (wz 97872) by (apply bv_eq; vm_compute; reflexivity).
    all: zh_drop_all_tac.
    all: pose proof (of_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs16; lia)) as FR2.
    all: assert (Hfr12 : frame c s st2 m m2 sp [])
           by (pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans & Lmono & _);
               exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ [] [] Hfr2
                        ltac:(rewrite Hs16; lia) (fun x H => H)))).
    all: pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s st2 m1' m2 _ g Hf1
                       (proj1 (Hapi g eq_refl)) Hkp2) as Hf2.
    all: clear FR Hfr1 Hfr2 Hkp2 Hhead Hzs.
    all: pose proof Hf2 as Hf2'; destruct Hf2' as [[_ Hrel2] _].
    all: destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 &
                            ao2 & q0 & q1 & q2 & q3 & Hhead & Hzs & _).
    all: unfold gz_head in Hhead; unfold zs_head, GZ_OFF_STRM in Hzs.
    all: cbv beta; destruct r as [o|e]; cbv iota in HR2 |- *.
    2, 4: (* lseek failed: -1 *)
      subst b0; unfold implM; apply impl_from_evt; zstep; zstep; zstep; first [if_lit | idtac];
      apply evt_done; ileave; apply implM_gret;
      eapply (of_exit (Some g) _ (-1)); [exact Henv| exact Henv2| exact Hfr12| exact FR2| | exact Hfc2| lia];
      split; [rewrite gzw_wz; reflexivity| split; [lia| exact Hf2]].
    all: destruct HR2 as [-> Ho].
    all: unfold implM; apply impl_from_evt.
    all: zstep; zstep; zstep; br K4.
    all: zstep; rewrite sx32_wz by lia; zstep; zstep; zstep; zstep; br K5.
    + (* writing: the offset *)
      apply evt_done. ileave.
      replace (g_mode g =? GZ_READ) with false
        by (symmetry; apply Z.eqb_neq; apply mod64_int_eq_l in K2; [unfold GZ_READ; lia| lia| lia]).
      apply implM_gret.
      eapply (of_exit (Some g) _ o); [exact Henv| exact Henv2| exact Hfr12| exact FR2| | exact Hfc2| lia].
      split; [rewrite gzw_wz; reflexivity| split; [lia| exact Hf2]].
    + (* reading: less avail_in; UBSan checks the subtraction for signed overflow *)
      zstep.
      rewrite (of_zx32 (s_ain (g_strm g))) by lia. try rewrite (unsigned_lit (s_ain (g_strm g))) by lia.
      zstep. zstep. zstep. zstep. ubr KO.
      apply evt_done. ileave.
      replace (g_mode g =? GZ_READ) with true
        by (symmetry; apply Z.eqb_eq; apply mod64_int_eq_l in K3; [exact K3| lia| lia]).
      apply implM_gret.
      eapply (of_exit (Some g) _ (o - s_ain (g_strm g)));
        [exact Henv| exact Henv2| exact Hfr12| exact FR2| | exact Hfc2| lia].
      split; [rewrite gzw_wz; reflexivity| split; [lia| exact Hf2]].
  - (* NULL: -1 *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. zstep. try if_lit.
    apply evt_done. ileave. apply implM_gret.
    eapply (of_exit None _ (-1)); [exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| lia].
    split; [rewrite gzw_wz; reflexivity| split; [lia| split; [reflexivity| intros g E; discriminate E]]].
Qed.

End GzOffset.
