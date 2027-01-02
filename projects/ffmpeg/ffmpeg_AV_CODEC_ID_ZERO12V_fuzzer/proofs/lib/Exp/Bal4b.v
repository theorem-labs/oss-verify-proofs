(* free_EMP's retention case rests on this: in a WF state, a small group whose next link is itself is the only
   member of its class's ring, so every other group of that class is full (avail = freed = 0) and not empty. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0q YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Lemma chain_self lk : forall l prev first x pr,
chain lk prev l first -> List.NoDup l -> List.In x l -> lk x = Some (pr, Some x) ->
first = x /\ exists l1, l = l1 ++ [x].
Proof.
induction l as [|y rest IH]; intros prev first x pr Hc Hn Hi Hl; [destruct Hi|].
cbn in Hc. destruct Hc as [Hy Hc]. inversion Hn as [|? ? Hny Hnr]; subst.
destruct Hi as [<-|Hi].
- rewrite Hl in Hy. injection Hy as _ Hx. destruct rest as [|z rest'].
  + cbn in Hx. split; [congruence | exists []; reflexivity].
  + cbn in Hx. subst. exfalso. apply Hny. first [apply List.in_eq | constructor | left; reflexivity].
- destruct (IH y first x pr Hc Hnr Hi Hl) as [Hf [l1 E]]. split; [exact Hf|]. exists (y :: l1). rewrite E. reflexivity.
Qed.
Lemma ring_self lk hd ms x pr : ring_ok lk hd ms -> List.In x ms -> lk x = Some (pr, Some x) -> ms = [x].
Proof.
intros [[Hn Hc] _] Hi Hl. destruct ms as [|m0 rest]; [destruct Hi|].
destruct (chain_self lk _ _ _ _ _ Hc Hn Hi Hl) as [<- [l1 E]].
destruct l1 as [|y l1]; [cbn in E; injection E as E; rewrite E; reflexivity |].
cbn in E. injection E as Ey Er. subst. exfalso. inversion Hn as [|? ? Hn0 _]. apply Hn0. apply List.in_or_app. right. apply List.in_eq.
Qed.
Lemma usedX_nil s g am : usedX [] s g am <-> lookup_used s g = Some am.
Proof.
unfold usedX, MTX, MT, lookup_used. cbn [memb existsb].
destruct (mlookup (st_metas s) g) as [[| |a]|]; split; intros H; try discriminate; try (injection H as ->); reflexivity.
Qed.
Theorem sole_others_full s q am : WF s -> lookup_used s q = Some am -> am_next am = Some q -> 0 <= am_sc am < 48 ->
forall q2 a2, lookup_used s q2 = Some a2 -> am_sc a2 = am_sc am -> q2 <> q -> am_avail a2 = 0 /\ am_freed a2 = 0.
Proof.
intros HW Lq Hn Hsc q2 a2 L2 Hs2 Hne.
destruct (inv_rings HW) as (_ & HR & _). destruct (HR (am_sc am) Hsc) as (ms & Rg & Mem & Out & _).
assert (Uq : usedX [] s q am) by (apply usedX_nil; exact Lq).
assert (U2 : usedX [] s q2 a2) by (apply usedX_nil; exact L2).
assert (Iq : List.In q ms) by (apply (proj2 (Mem q am Uq eq_refl)); rewrite Hn; intros E; injection E as _ E; discriminate).
assert (Lk : alinks [] s (am_sc am) q = Some (am_prev am, Some q)).
{ unfold alinks. pose proof Uq as U. unfold usedX in U. rewrite U, Z.eqb_refl, Hn. reflexivity. }
pose proof (ring_self _ _ _ _ _ Rg Iq Lk) as ->.
apply (Out q2 a2 U2 Hs2). intros [E|[]]. apply Hne. symmetry. exact E.
Qed.
Corollary sole_others_nonempty s q am : WF s -> lookup_used s q = Some am -> am_next am = Some q -> 0 <= am_sc am < 48 ->
forall q2 a2, lookup_used s q2 = Some a2 -> am_sc a2 = am_sc am -> q2 <> q -> ~ gempty a2.
Proof.
intros HW Lq Hn Hsc q2 a2 L2 Hs2 Hne [H0 H]. destruct (sole_others_full s q am HW Lq Hn Hsc q2 a2 L2 Hs2 Hne) as [A F].
specialize (H 0 ltac:(lia)). rewrite A, F in H. discriminate.
Qed.
End a.
Print Assumptions sole_others_nonempty.
