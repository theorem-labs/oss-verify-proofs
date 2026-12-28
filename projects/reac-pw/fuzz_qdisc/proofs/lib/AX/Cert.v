(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YN3v YI04 YK04 YA0i YA0n YA0o YA0q YN2j.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AX Require Import Img.
Import ListNotations.
Open Scope Z_scope.
(* Boolean checks over a symbolic state, and the lemmas and tactics that take a checked fact where a proof over one
   image ran vm_compute. An image's instance evaluates the checks once; nothing here computes over an image. *)
Definition not_ecall (st : run_status) : bool := match st with RS_ecall => false | _ => true end.
Definition reg_is (ss : sstate) (r : reg) (e : sv) : bool := sv_eqb (sr_get (ss_regs ss) r) e.
Definition chunk_is (ss : sstate) (i j : nat) (b : option nat) (off : Z) (n : N) (e : sv) : bool :=
match nth_error (ss_mem ss) i with
| Some r => obase_eqb (r_base r) b &&
  match nth_error (r_chunks r) j with Some (mkChunk o (CVal n' e')) => (o =? off) && N.eqb n' n && sv_eqb e' e | _ => false end
| None => false
end.
Fixpoint lst_eqb {A} (f : A -> A -> bool) (a b : list A) : bool :=
match a, b with [], [] => true | x :: a', y :: b' => f x y && lst_eqb f a' b' | _, _ => false end.
Lemma lst_eqb_eq {A} (f : A -> A -> bool) : (forall x y, f x y = true -> x = y) -> forall a b, lst_eqb f a b = true -> a = b.
Proof.
intros Hf. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
apply andb_prop in H as [H1 H2]. rewrite (Hf _ _ H1), (IH _ H2). reflexivity.
Qed.
Definition wins_eqb := lst_eqb win_eqb.
Lemma wins_eqb_eq : forall a b, wins_eqb a b = true -> a = b.
Proof. exact (lst_eqb_eq win_eqb win_eqb_eq). Qed.
Definition rg_eqb (a b : region) : bool :=
obase_eqb (r_base a) (r_base b) && (r_lo a =? r_lo b) && (r_hi a =? r_hi b) && (r_wlo a =? r_wlo b) && (r_whi a =? r_whi b)
&& lst_eqb chunk_eqb (r_chunks a) (r_chunks b).
Lemma rg_eqb_eq : forall a b, rg_eqb a b = true -> a = b.
Proof.
intros [b1 l1 h1 wl1 wh1 c1] [b2 l2 h2 wl2 wh2 c2] H. unfold rg_eqb in H. cbn in H.
repeat (apply andb_prop in H as [H ?]). apply obase_eqb_eq in H. repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end.
match goal with E : lst_eqb _ _ _ = true |- _ => apply (lst_eqb_eq chunk_eqb chunk_eqb_eq) in E end. subst. reflexivity.
Qed.
Definition sm_eqb := lst_eqb rg_eqb.
Lemma sm_eqb_eq : forall a b, sm_eqb a b = true -> a = b.
Proof. exact (lst_eqb_eq rg_eqb rg_eqb_eq). Qed.
Definition negk (k : acond) : acond := mkAC (neg_bc (ac_c k)) (ac_a k) (ac_b k).
Section c.
Variable segs : list Segment.
Context {fx : FPState}.
Lemma reg_is_get : forall (H : word -> bool) E ss ms r e,
st_ok segs E ss (restrict H ms) -> reg_is ss r e = true -> getr (ms_regs ms) r = sv_denot E e.
Proof. intros H E ss ms r e HS Hr. apply sv_eqb_eq in Hr. rewrite (st_ok_restrict_reg segs H E ss ms r HS), Hr. reflexivity. Qed.
Lemma SRr_branch_k : forall W E ss ms model Q k,
st_ok segs E ss (restrict (w_H W) ms) ->
(branch_taken (ac_c k) (sv_denot E (ac_a k)) (sv_denot E (ac_b k)) = true ->
st_ok segs E (add_cond ss k) (restrict (w_H W) ms) -> SRr segs W (mkCfg ms model) Q) ->
(branch_taken (ac_c k) (sv_denot E (ac_a k)) (sv_denot E (ac_b k)) = false ->
st_ok segs E (add_cond ss (negk k)) (restrict (w_H W) ms) -> SRr segs W (mkCfg ms model) Q) ->
SRr segs W (mkCfg ms model) Q.
Proof. intros W E ss ms model Q [c a b]. exact (SRr_sym_branch segs W E ss ms model Q c a b). Qed.
Variable tbl : ctable.
Hypothesis tbl_ok : table_ok segs tbl.
Hypothesis Hwx : wx_segs_nowrap segs.
Definition ret_b (ss : sstate) : bool :=
match ss_resv ss, clookup tbl (ss_pc ss) with None, Some w => w =? RET_WORD_r | _, _ => false end.
(* a run whose result r is named: the instance proves  sym_runN ... = r  by conversion and not_ecall by its checks *)
Lemma SRr_run_eq : forall W n E ss r ms model Q,
st_ok segs E ss (restrict (w_H W) ms) -> sym_runN segs tbl n ss = r -> not_ecall (snd r) = true ->
(forall ms' mat', st_ok segs E (fst r) (restrict (w_H W) ms') ->
frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms') ->
frame_of E (ss_mem ss) (mrestrict (w_H W) (ms_mem ms)) (mrestrict (w_H W) (ms_mem ms')) ->
SRr segs W (mkCfg ms' (with_vm_backing (m_vm_lazy model) mat' model)) Q) ->
SRr segs W (mkCfg ms model) Q.
Proof.
intros W n E ss [s st] ms model Q HS Hr Hne Hk. apply (SRr_run_gen segs tbl tbl_ok Hwx W n E ss s st ms model Q HS Hr).
intros ms' mat'. destruct st; [exact (Hk ms' mat') | discriminate Hne | exact (Hk ms' mat')].
Qed.
Lemma SRr_run_to_eq : forall W n stop E ss r ms model Q,
st_ok segs E ss (restrict (w_H W) ms) -> sym_run_toN segs tbl n stop ss = r -> not_ecall (snd r) = true ->
(forall ms' mat', st_ok segs E (fst r) (restrict (w_H W) ms') ->
frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms') ->
frame_of E (ss_mem ss) (mrestrict (w_H W) (ms_mem ms)) (mrestrict (w_H W) (ms_mem ms')) ->
SRr segs W (mkCfg ms' (with_vm_backing (m_vm_lazy model) mat' model)) Q) ->
SRr segs W (mkCfg ms model) Q.
Proof.
intros W n stop E ss [s st] ms model Q HS Hr Hne Hk. apply (SRr_run_to_gen segs tbl tbl_ok Hwx W n stop E ss s st ms model Q HS Hr).
intros ms' mat'. destruct st; [exact (Hk ms' mat') | discriminate Hne | exact (Hk ms' mat')].
Qed.
Lemma SRr_ret_c : forall W E ss ms md Q,
st_ok segs E ss (restrict (w_H W) ms) -> ret_b ss = true ->
(forall mat', Q W (mkCfg (mkst (ms_regs ms) (v_jalr (getr (ms_regs ms) 1) 0) (ms_mem ms) (seg_rom segs))
(with_vm_backing (m_vm_lazy md) mat' md))) ->
SRr segs W (mkCfg ms md) Q.
Proof.
intros W E ss ms md Q HS Hb HQ. unfold ret_b in Hb.
destruct (ss_resv ss) eqn:Hr; [discriminate|]. destruct (clookup tbl (ss_pc ss)) eqn:Hc; [|discriminate].
apply Z.eqb_eq in Hb. subst. exact (SRr_ret_at segs tbl tbl_ok Hwx W E ss ms md Q HS Hr Hc HQ).
Qed.
End c.
Ltac csplit C :=
repeat lazymatch type of C with andb _ _ = true => let D := fresh "C" in apply andb_prop in C as [C D] end.
Ltac urun HS N r :=
lazymatch type of HS with st_ok ?segs ?E ?ss (restrict (w_H ?W) ?ms) =>
lazymatch goal with K : aimg_ok ?I |- _ =>
eapply (SRr_run_eq segs (ai_rtA I) (ai_tbl_ok I K) (ai_nowrap I K) W FUEL E ss r ms _ _ HS eq_refl N); clear HS; srr_after_run HS
end end.
Ltac urunto HS stop N r :=
lazymatch type of HS with st_ok ?segs ?E ?ss (restrict (w_H ?W) ?ms) =>
lazymatch goal with K : aimg_ok ?I |- _ =>
eapply (SRr_run_to_eq segs (ai_rtA I) (ai_tbl_ok I K) (ai_nowrap I K) W FUEL stop E ss r ms _ _ HS eq_refl N); clear HS;
cbv beta iota; srr_after_run HS
end end.
Ltac ubranch HS k :=
lazymatch type of HS with st_ok ?segs ?E ?ss (restrict (w_H ?W) ?ms) =>
apply (SRr_branch_k segs W E ss ms _ _ k HS); clear HS; let Hc := fresh "Hc" in intros Hc HS; cbn [ac_c ac_a ac_b] in Hc
end.
(* a register's value read from a checked fact F: Hr is  getr regs r = v  with v the fact's expression in E (a
   chunk's bytes: AX/F0xG.v's memv_f) *)
Ltac rreg_f HS r Hr F :=
lazymatch type of HS with st_ok ?segs ?E ?ss (restrict ?H ?ms) =>
pose proof (reg_is_get segs H E ss ms r _ HS F) as Hr; cbn [ms_regs restrict mkst sv_denot] in Hr;
rewrite ?Z.add_0_r, ?Z_to_bv_bv_unsigned in Hr
end.
Ltac rreg_c HS r Hr :=
lazymatch type of HS with st_ok _ _ ?ss _ =>
lazymatch goal with C : reg_is ss r _ = true |- _ => rreg_f HS r Hr C end end.
