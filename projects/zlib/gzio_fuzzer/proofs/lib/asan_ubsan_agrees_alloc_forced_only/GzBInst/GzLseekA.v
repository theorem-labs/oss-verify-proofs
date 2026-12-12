(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ImageA ITree Nodes Decode RzCPS NodesA SysStep RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzObsB MuslLseekB GzWriteB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzLseekA () := KReplay.lz_vm "##>oI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6GzInst4GzSt3GSt00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic2eq00!td{8seek_ans00C!t1z:!t1$ghostK!u<~!u<%2!u<{3gfd!we29Datatypes6option00I4ELinuxProcessSemantics?!s<25State7FdEntry!xg4!t$,4prod00C!s~J2Fs4pathI45stdpp9bitvector;definitions2bv00K!zH=N02!sD=8positive!sKI3!wWo3Lib8RelSpecF7fe_file!vZ=list!vZP9fs_lookup!y]{5gs_fsC6!taI3Sys2Fs9ReadWrite:l!{P$baseC!xQ@7Z_to_bv!usK6BvBase8len_word!tpcde!~L~!~L+1!ys|5fe_atC!~,P6EINVAL!um~!um&3!tfQ5EBADF!#9R8or00C!s@76eq_ind!s\84True!#:L95False!#3e-!s_41!t?89!s_$_ind!sE87f_equal!#4e=Z!#4@H1K!v$;2!s@9eq!sZ>1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* The model's lseek                                                         *)
(* ------------------------------------------------------------------------- *)

(** The ghost's new entry for a successful seek. *)
Definition lst_of (s : GSt) (fd : Z) (e' : FdEntry) : GSt := set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s.

(** [g_sys_lseek]'s guard: the model takes the call. *)
Definition lguard (s : GSt) (fd off whence : Z) : bool :=
  fd_rangeb fd && match seek_ghost s fd off whence with
                  | SkNone => false
                  | SkErr _ => true
                  | SkTo r e' => negb (is_wfd s fd) || wr_roomb (lst_of s fd e') fd 0
                  end.

(** The answer the ghost names, and the state after. *)
Definition lexp (s : GSt) (fd off whence : Z) : Z :=
  match seek_ghost s fd off whence with SkErr e => - e | SkTo r _ => bv_unsigned r | SkNone => 0 end.
Definition lst (s : GSt) (fd off whence : Z) : GSt :=
  match seek_ghost s fd off whence with SkTo _ e' => lst_of s fd e' | _ => s end.

Definition lres (v : Z) : Z + Z := if sys_failed v then inr (- v) else inl v.

(** [c_lseek] at the instance. *)
Definition cl (fd off whence : Z) : M GSt (Z + Z) := mbind (g_sys_lseek fd off whence) (fun r => mret (lres r)).

Lemma cl_false : forall fd off whence s, lguard s fd off whence = false -> cl fd off whence s = Ret Unr.
Proof.
  intros fd off whence s G. unfold lguard in G. unfold cl, g_sys_lseek, mbind, mget, ebind. cbn [bind fst snd].
  destruct (fd_rangeb fd); cbn [negb andb] in G |- *; [| reflexivity].
  unfold lst_of in G. destruct (seek_ghost s fd off whence) as [r e'|e|]; [| discriminate| reflexivity].
  cbv zeta. rewrite G. reflexivity.
Qed.

Lemma cl_node_step : forall fd off whence s mo, lguard s fd off whence = true ->
  prog_free node gnstepA (cl fd off whence s) mo -> exists rsp mo1 evs, gnstepA (NLseek fd off whence) mo rsp mo1 evs.
Proof.
  intros fd off whence s mo G H. unfold lguard in G. apply andb_true_iff in G as [R G].
  unfold cl, g_sys_lseek, mbind, mget, ebind in H. cbn [bind fst snd] in H. rewrite R in H. cbn [negb] in H.
  unfold lst_of in G. destruct (seek_ghost s fd off whence) as [r e'|e|]; [| | discriminate].
  - cbv zeta in H. rewrite G in H. unfold msys, enode, mput, mret in H. cbn [bind fst snd prog_free] in H.
    destruct H as [H _]. exact H.
  - unfold msys, enode, mret in H. cbn [bind fst snd prog_free] in H. destruct H as [H _]. exact H.
Qed.

Lemma cl_unr_path : forall fd off whence s mo rsp mo1 evs,
  lguard s fd off whence = true -> gnstepA (NLseek fd off whence) mo rsp mo1 evs ->
  dec_exact (lexp s fd off whence) rsp = None -> tpath gnstepA (cl fd off whence s) mo (evs ++ []) Unr mo1.
Proof.
  intros fd off whence s mo rsp mo1 evs G Hst Hd. unfold lguard in G. apply andb_true_iff in G as [R G].
  unfold lexp in Hd. unfold cl, g_sys_lseek, mbind, mget, ebind. cbn [bind fst snd]. rewrite R. cbn [negb].
  unfold lst_of in G. destruct (seek_ghost s fd off whence) as [r e'|e|]; [| | discriminate].
  - cbv zeta. rewrite G. unfold msys, enode, mput, mret. cbn [bind fst snd tpath].
    exists rsp, mo1, evs, []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn [bind fst snd tpath].
    repeat split.
  - unfold msys, enode, mret. cbn [bind fst snd tpath].
    exists rsp, mo1, evs, []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn [bind fst snd tpath].
    repeat split.
Qed.

Lemma cl_ok_path : forall fd off whence s mo rsp mo1,
  lguard s fd off whence = true -> gnstepA (NLseek fd off whence) mo rsp mo1 [] ->
  dec_exact (lexp s fd off whence) rsp = Some (lexp s fd off whence) ->
  tpath gnstepA (cl fd off whence s) mo [] (Ok (lres (lexp s fd off whence), lst s fd off whence)) mo1.
Proof.
  intros fd off whence s mo rsp mo1 G Hst Hd. unfold lguard in G. apply andb_true_iff in G as [R G].
  unfold lexp, lst in *. unfold cl, g_sys_lseek, mbind, mget, ebind. cbn [bind fst snd]. rewrite R. cbn [negb].
  unfold lst_of in *. destruct (seek_ghost s fd off whence) as [r e'|e|]; [| | discriminate].
  - cbv zeta. rewrite G. unfold msys, enode, mput, mret. cbn [bind fst snd tpath].
    exists rsp, mo1, [], []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn [bind fst snd tpath].
    repeat split.
  - unfold msys, enode, mret. cbn [bind fst snd tpath].
    exists rsp, mo1, [], []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn [bind fst snd tpath].
    repeat split.
Qed.

Lemma dec_exact_Some_l : forall x rsp v, dec_exact x rsp = Some v -> dec_ret rsp = Some v /\ v = x.
Proof.
  intros x rsp v H. unfold dec_exact in H. destruct (dec_ret rsp) as [v'|]; [| discriminate].
  destruct (Z.eqb_spec v' x); [| discriminate]. injection H as <-. auto.
Qed.

(** The step and the model's run reaching no [Unr]: the step's answer is the ghost's. *)
Lemma lseek_step_ans : forall fd off whence s mo rsp mo1 evs,
  lguard s fd off whence = true -> unr_free node gnstepA (cl fd off whence s) mo ->
  gnstepA (NLseek fd off whence) mo rsp mo1 evs ->
  evs = [] /\ lseek_res fd off whence mo rsp mo1 /\ dec_exact (lexp s fd off whence) rsp = Some (lexp s fd off whence).
Proof.
  intros fd off whence s mo rsp mo1 evs G Hu Hst.
  destruct (dec_exact (lexp s fd off whence) rsp) as [v|] eqn:Hd.
  2:{ exfalso. exact (Hu _ _ (cl_unr_path fd off whence s mo rsp mo1 evs G Hst Hd)). }
  destruct (dec_exact_Some_l _ _ _ Hd) as [_ ->].
  destruct Hst as [_ [[Hn _] _]]. cbn [nstep] in Hn. destruct Hn as [-> Hr]. auto.
Qed.

(** lseek's results (Lib/Nodes' [lseek_res]): a plain answer, and the model with the fd moved or unchanged. *)
Lemma lseek_res_shape : forall fd off whence mo eff mo',
  lseek_res fd off whence mo eff mo' -> (exists r, eff = eff0 r) /\ (mo' = mo \/ exists F, mo' = with_fds F mo).
Proof.
  intros fd off whence mo eff mo' H. unfold lseek_res in H. cbv zeta in H.
  destruct (fd_lookup (m_fds mo) (wz fd)) as [e|].
  - destruct (fe_file e) as [[p cur]|]; [| contradiction].
    destruct (fs_lookup (m_fs mo) p) as [data|]; [| contradiction].
    destruct (lseek_base (wz whence) cur (len_word data)) as [base|]; [| contradiction].
    destruct (lseek_dest base (wz off)) as [r|]; destruct H as [-> ->].
    + split; [exists r; reflexivity | right; eexists; reflexivity].
    + split; [exists (errno_ret EINVAL); reflexivity | left; reflexivity].
  - destruct H as [-> ->]. split; [exists (errno_ret EBADF); reflexivity | left; reflexivity].
Qed.

Lemma lseek_dest_lt : forall base o r, lseek_dest base o = Some r -> bv_unsigned r < 2 ^ 63.
Proof.
  intros base o r Ed. unfold lseek_dest in Ed. cbv zeta in Ed.
  destruct ((0 <=? bv_unsigned base + bv_signed o) && (bv_unsigned base + bv_signed o <? 2 ^ 63)) eqn:C;
    [| discriminate]. injection Ed as <-. apply andb_true_iff in C as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2.
  rewrite unsigned_lit by lia. exact C2.
Qed.

Lemma ret_z_small : forall r : word, bv_unsigned r < 2 ^ 63 -> ret_z r = bv_unsigned r.
Proof.
  intros r Hr. pose proof (bv_unsigned_in_range 64 r) as R.
  rewrite <- (Z_to_bv_bv_unsigned r) at 1. apply ret_z_lit. lia.
Qed.

(** The kernel's answer is the ghost's error. *)
Lemma lseek_res_err : forall fd off whence mo eff mo' e, 1 <= e <= 4095 ->
  lseek_res fd off whence mo eff mo' -> dec_exact (- e) eff = Some (- e) -> eff = efferr e /\ mo' = mo.
Proof.
  intros fd off whence mo eff mo' e He H Hd. apply dec_exact_Some_l in Hd as [Hd _].
  unfold lseek_res in H. cbv zeta in H.
  destruct (fd_lookup (m_fds mo) (wz fd)) as [en|].
  - destruct (fe_file en) as [[p cur]|]; [| contradiction].
    destruct (fs_lookup (m_fs mo) p) as [data|]; [| contradiction].
    destruct (lseek_base (wz whence) cur (len_word data)) as [base|]; [| contradiction].
    destruct (lseek_dest base (wz off)) as [r|] eqn:Ed; destruct H as [-> ->].
    + exfalso. rewrite dec_ret_eff0 in Hd. injection Hd as Hd. rewrite ret_z_small in Hd by exact (lseek_dest_lt _ _ _ Ed).
      pose proof (bv_unsigned_in_range 64 r). lia.
    + unfold efferr in Hd. rewrite dec_ret_eff0, ret_z_errno in Hd by (unfold EINVAL; lia). injection Hd as Hd.
      assert (e = EINVAL) by lia. subst e. split; reflexivity.
  - destruct H as [-> ->]. unfold efferr in Hd. rewrite dec_ret_eff0, ret_z_errno in Hd by (unfold EBADF; lia).
    injection Hd as Hd. assert (e = EBADF) by lia. subst e. split; reflexivity.
Qed.

(** The kernel's answer is the ghost's offset. *)
Lemma lseek_res_ok : forall fd off whence mo eff mo' (r : word), bv_unsigned r < 2 ^ 63 ->
  lseek_res fd off whence mo eff mo' -> dec_exact (bv_unsigned r) eff = Some (bv_unsigned r) -> eff = eff0 r.
Proof.
  intros fd off whence mo eff mo' r Hr H Hd. apply dec_exact_Some_l in Hd as [Hd _].
  unfold lseek_res in H. cbv zeta in H.
  destruct (fd_lookup (m_fds mo) (wz fd)) as [en|].
  - destruct (fe_file en) as [[p cur]|]; [| contradiction].
    destruct (fs_lookup (m_fs mo) p) as [data|]; [| contradiction].
    destruct (lseek_base (wz whence) cur (len_word data)) as [base|]; [| contradiction].
    destruct (lseek_dest base (wz off)) as [r'|] eqn:Ed; destruct H as [-> _].
    + rewrite dec_ret_eff0 in Hd. injection Hd as Hd. rewrite ret_z_small in Hd by exact (lseek_dest_lt _ _ _ Ed).
      f_equal. apply bv_eq. exact Hd.
    + exfalso. unfold efferr in Hd. rewrite dec_ret_eff0, ret_z_errno in Hd by (unfold EINVAL; lia). injection Hd as Hd.
      pose proof (bv_unsigned_in_range 64 r). unfold EINVAL in Hd. lia.
  - destruct H as [-> _]. exfalso. unfold efferr in Hd. rewrite dec_ret_eff0, ret_z_errno in Hd by (unfold EBADF; lia).
    injection Hd as Hd. pose proof (bv_unsigned_in_range 64 r). unfold EBADF in Hd. lia.
Qed.

(** the plain instance's two facts of the ghost's answer *)
Lemma seek_ghost_err_l : forall s fd off whence e, seek_ghost s fd off whence = SkErr e -> e = EBADF \/ e = EINVAL.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzLseekA ()) [] "##Mep%1p'2g0000g001NS10Q!s%'g001lS11g002FS12g003if4f3f2f1O4g005LS13f0O1O3g006of5f4O2g008KS14g008mS15O1Q14Q15Q11Q12!s2'2f0Q!sJ$9eS16g00:ES17g00;5S18g00;XS19g00<6S1:Q!s%1g00<[S1;O1O1S1<O1S1=O1!s$%S1>O1S1?O2S1@Q!u,$=@S1Af0O1Q16Q17Q1?!tN->aQ18Q19Q!si%S1BO1S1C!s`%?AS1Dg00@6S1Ef;O1f1O!u9%?!sG%ATS1Fg00BXS1GQ1>f9O2f1g00C>S1HQ1Bf0O2S1IO3!s\/D6S1Jf0Q!sY%;O2!vT$E:S1Kf0g00F]S1Lf6f0O2O2Q13g00H<S1MO1i201xi211rn101120000210121!x0$I1S1Ni224base!sH2200Q1Ni234data!sC/112300i242p0i251pi263curn2001124000121125126Q1N!sa2400S1O!tt%JTS1PO1i271e!sM2700Q13f3!yD&KHS1Q!y%$0f4Q1PO3!s3,MO3O2i281HpB1128f0!yU-OQ13f4O1O3Q1Af1!yt&@!s-'!y|-@!xT&!xb2Q!xK$Q1DQ1Ef>!xA2Q1F!w\&<O2f1Q!x$0Q!w{->O2S1RO2Q1Kf0Q1Lf9!wt+Q1MO1!we5!vX2!wX+!wP5!w>LQ13f7!v%%!vj'8!vj/8!vj&S1S!vh,@!v0-!vJ%!v???!v?<=!v?A?!v+%!v<&:!v<~!v<$3f9!v#1:!v#/:!v#&!u|,!uv/!uh1@!uh7R!ua?@!ua0;!uamQ13f<!uM%!ti$AO1f2!ti&C!{X&C!u<2!x1&!wr1AO2f4!u7=C!u70>!u7XS1T!u:<?!wa1@!wa/@!zb+U!wd,!uK+TQ13f@!se%!uC'BO2f5Q!#6\$1O2!uJ'O1S1V!uU'!v1+?!v13!ul,F!ul0A!ulCS1W!x$:3fC!uW1D!uW/D!uW+X!uW,!tq+WQ13fD!se%Jf1!ti&G!tY%!uE=!u'&D!u'%S1Y!wt?3fG!tn1H!tn/H!|&4!t?+YQ13fH!#7X&bS1Z!s=$Kf1Q1LfE!wD$2!s9$2p-0f0g00L>S1[g00LZS1\Q1\i291si2:2e'n0112900032!}p%:1012700i2;2e0pB012;g00M7S1]Q13fIO1f0O6Q1\g00MSS1^!u9,J!u9/J!u9&f0O2i2<2H0pB212<!sy$8i2=2b!t,%=!#>D$!uT%!vO%Q13fF!uY&N2S1_!sB$0!uL%Q1!uL%NOS1`!#?_$NmS1aQ1aQ1:Q!#?h$!#?^&bf0Q1b!u\<!uV%!tE/G!uV'1!t?$MfG!uH'Q1MfHO3Q1Z!s3%!s+$!uq'0!uq/0!x++0127S1cg00OR!sl+!sQ-!s4$M!u^$OlS1d!s9%O2O3fIf0O6!vK%f0O1!v[1>1oi2?1b!yp%>!~9'?01f1!sR&>!sR%!s+$?!w%/NQ13fB!z;%Z!s8'!yE+Q!y8$Q1[!vRBS1eQ!y$%C!y$+Q1^Q1Xf0O2!t|/!tr'1!tr'0!tr3i2@1l!s1$@!tw4>!tw2!tD'?!tD1U!tDB@!tD5!s+$!w$%5f1f0O2!#:d%501!#:d'?!sF$4!te46!te:7!te1S!teB5!v'7A2en!s2$A!|$2P!za%2!tJ%!{{5Q1`!{k$<!{b%ff0Q1f!{bG!t#&3!{b1Pf3!zf,Pf4!{b,PQ!{:$PF!sD+!{:0P!{:$Q!{5&P!{5$5!{5?B1f!v72B!{0:7i2C6whence!s6$Ci2D3off!s3$Di2E2fd!s2$E!s+$9o").
Qed.

Lemma seek_ghost_to_l : forall s fd off whence r e', seek_ghost s fd off whence = SkTo r e' -> bv_unsigned r < 2 ^ 63.
Proof.
  intros s fd off whence r e' H. unfold seek_ghost in H.
  destruct (gfd s fd) as [en|]; [| discriminate].
  destruct (fe_file en) as [[p cur]|]; [| discriminate].
  destruct (fs_lookup (gs_fs s) p); [| discriminate].
  destruct (lseek_base _ _ _) as [base|]; [| discriminate].
  destruct (lseek_dest base (wz off)) as [r'|] eqn:Ed; [| discriminate]. injection H as <- _.
  exact (lseek_dest_lt _ _ _ Ed).
Qed.

(* ------------------------------------------------------------------------- *)
(* The client's memory across a failing lseek                                *)
(* ------------------------------------------------------------------------- *)

Definition inb (l : list (Z * Z)) (a : Z) : bool := existsb (fun iv => (fst iv <=? a) && (a <? snd iv)) l.

Lemma inb_true : forall l a, inb l a = true -> in_ranges l a.
Proof.
  induction l as [|[lo hi] l IH]; intros a H; cbn in H; [discriminate|].
  apply orb_true_iff in H as [H|H].
  - apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    exists lo, hi. split; [left; reflexivity | lia].
  - destruct (IH a H) as (lo' & hi' & Hin & Ha). exists lo', hi'. split; [right; exact Hin | exact Ha].
Qed.

Lemma inb_false : forall l a, inb l a = false -> ~ in_ranges l a.
Proof.
  induction l as [|[lo hi] l IH]; intros a H (lo' & hi' & Hin & Ha); [destruct Hin|].
  cbn in H. apply orb_false_iff in H as [H1 H2]. destruct Hin as [E|Hin].
  - injection E as <- <-. apply andb_false_iff in H1 as [H1|H1]; [apply Z.leb_gt in H1 | apply Z.ltb_ge in H1]; lia.
  - apply (IH a H2). exists lo', hi'. split; assumption.
Qed.

(** errno's cell is client static memory. *)
Lemma errno_static : forall a, TP_A - 164 <= a < TP_A - 160 -> client_static a.
Proof.
  intros a Ha. unfold TP_A in Ha.
  assert (Ec : a = TP_A - 164 \/ a = TP_A - 163 \/ a = TP_A - 162 \/ a = TP_A - 161) by (unfold TP_A; lia).
  destruct Ec as [ -> | [ -> | [ -> | -> ] ] ]; (split; [apply inb_true | apply inb_false]; vm_compute; reflexivity).
Qed.

(** A kept byte of the caller is at or above sp, or below lo. *)
Lemma keptA_split : forall c s m O sp tp lo a, genvA c s m O sp tp lo -> keptA c (bv_unsigned sp) a ->
  bv_unsigned sp <= a \/ a < lo.
Proof.
  intros c s m O sp tp lo a E Hk. pose proof E as (_ & LOSP & LOI & SPU & _ & _ & _ & CL & CF & _ & _ & SH & _).
  destruct Hk as [H|[H|[H|[H|H]]]].
  - left. exact H.
  - right. destruct H as [(l & h & Hin & H1 & H2) _]. destruct (cstatic_range l h Hin). unfold SEGTOP_A in LOI. lia.
  - right. destruct H as (p & n & Hin & Ha). rewrite Forall_forall in CL. destruct (CL (p, n) Hin) as [C _].
    unfold chunk_iv in C. cbn in C. lia.
  - right. destruct H as (f & k & Hin & Ha). rewrite Forall_forall in CF. destruct (CF (f, k) Hin) as [C _].
    unfold frame_iv in C. cbn in C. pose proof (fs_size_pos k). lia.
  - right. destruct H as (f & k & Hin & F0 & Ha). rewrite Forall_forall in CF. destruct (CF (f, k) Hin) as [C _].
    unfold frame_iv in C. cbn in C.
    assert (shad (f + fs_size k) <= shad USTACK_TOP) by (unfold shad; apply Z.add_le_mono_r; apply Z.div_le_mono; lia).
    lia.
Qed.

(** A call that changes the caller's memory only in [W], where [W] misses every kept byte outside [X]. *)
Lemma gframeA_munch : forall c s m m' sp X W, munch W m m' -> wmono bsegs m m' ->
  (forall a, keptA c (bv_unsigned sp) a -> outside X a -> outside W a) -> gframeA c s s m m' sp X.
Proof.
  intros c s m m' sp X W MU WM HW.
  split; [| split; [reflexivity | split; [reflexivity | apply ghost_keep_refl]]].
  intros a Ha Hk Hx. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact (HW a Hk Hx).
Qed.

(** A frame that keeps the ghost, then the ghost moved as lseek moves it. *)
Lemma gframeA_ghost_l : forall c s s' m m' sp X, gframeA c s s m m' sp X -> gs_p s' = gs_p s -> ghost_keep s s' ->
  gframeA c s s' m m' sp X.
Proof.
  intros c s s' m m' sp X (Fm & _ & _ & _) Ep GK. split; [exact Fm|]. rewrite Ep.
  split; [reflexivity|]. split; [reflexivity | exact GK].
Qed.

Lemma lst_p : forall s fd off whence, gs_p (lst s fd off whence) = gs_p s.
Proof. intros s fd off whence. unfold lst, lst_of. destruct (seek_ghost s fd off whence); reflexivity. Qed.

Lemma lst_keep : forall s fd off whence, lguard s fd off whence = true -> ghost_keep s (lst s fd off whence).
Proof.
  intros s fd off whence G. unfold lguard in G. apply andb_true_iff in G as [_ G]. unfold lst.
  destruct (seek_ghost s fd off whence) as [r e'|e|] eqn:Esk; [| apply ghost_keep_refl| apply ghost_keep_refl].
  exact (ghost_keep_seek fd off whence r e' s Esk G).
Qed.

Lemma nretA_svc_l : forall R F pc x8 fc rv m ro r,
  nretA (MSsvc R F pc x8 fc rv m ro) (mkEffect r [] []) = MS (bvmap_set 10 r R) F (pc + Z_to_bv 64 4)%bv fc None m ro.
Proof. reflexivity. Qed.


(* ------------------------------------------------------------------------- *)
(* lseek_cspecA                                                              *)
(* ------------------------------------------------------------------------- *)

Section LseekA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
(** The gz layer's lseek is GzInst/GzSt's (GzInst/GzSt's [gzops] has it by definition). *)
Hypothesis HCL : forall fd off whence, c_lseek gops fd off whence = cl fd off whence.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcl : cpc_of CLseek = E_LSEEK.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Theorem gA_lseek_cspecA : lseek_cspecA gops gaddr genvA gframeA clA_live clA_frames RT gnstepA cpc_of cstack_of.
Proof.
  unfold lseek_cspecA, GzContractsB.call_contract_A.
  intros O fd off whence Hfd Hwh Hoff ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf HENV (Ha0 & Ha1 & Ha2 & ERRC) HBS Hlo Hsp Hfc FDO MST ART0 CALLOK HCEIL HFK HCR
    HLV HA.
  rewrite Hcpcl in HA. rewrite HCL. unfold implMA. intros [Hu Hpf].
  destruct (lguard s fd off whence) eqn:G.
  2:{ exfalso. apply (Hu [] (cfg_model cf)). rewrite (cl_false fd off whence s G). cbn. repeat split. }
  pose proof G as G'. unfold lguard in G'. apply andb_true_iff in G' as [FDR _].
  assert (FD3 : 3 <= fd < 2 ^ 32).
  { unfold fd_rangeb in FDR. apply andb_true_iff in FDR as [R1 R2]. apply Z.leb_le in R1. apply Z.ltb_lt in R2. lia. }
  destruct (cl_node_step fd off whence s (cfg_model cf) G Hpf) as (rsp & mo1 & evs & Hst).
  destruct (lseek_step_ans fd off whence s (cfg_model cf) rsp mo1 evs G Hu Hst) as (-> & HRES & HDX).
  pose proof HENV as (GENV & Htp & Hlive & Hcl & Hcf & Hlen).
  pose proof GENV as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & _).
  pose proof CALLOK as (_ & LOW & LOR & SPT & SPA).
  assert (HA0 : a0 = wz fd) by (rewrite Ha0; unfold gzw; apply bv_eq; rewrite !unsigned_lit_wrap; apply Z.mod_mod; lia).
  assert (HA1 : a1 = wz off) by (rewrite Ha1; unfold gzw; apply bv_eq; rewrite !unsigned_lit_wrap; apply Z.mod_mod; lia).
  assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. cbn in USR.
  assert (ETP : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; lia).
  set (F0 := m_fds (cfg_model cf)) in *. set (fs0 := m_fs (cfg_model cf)) in *.
  pose proof (asta_pmfd_w RT _ _ _ _ HA) as HAS. fold F0 fs0 in HAS. rewrite ESP in HAS.
  (* the trap's answer at every model with the entry's fds and file system *)
  assert (KM : forall mo, ARTM RT Σ mo /\ PMfd F0 fs0 mo ->
                 exists mo', lseek_res fd off whence mo rsp mo' /\ (ARTM RT Σ mo' /\ PMfd (m_fds mo1) (m_fs mo1) mo')).
  { intros mo (HAR & HF & HS).
    assert (Ho : NodeObs.obsF (cfg_model cf) mo) by (split; symmetry; assumption).
    destruct (NodeObs.nstepF_obs (NLseek fd off whence) (cfg_model cf) mo rsp mo1 [] Ho
                (conj eq_refl (proj1 (proj1 (proj2 Hst))))) as (mo2 & [_ Hst2] & [E1 E2]).
    cbn [nstep] in Hst2. destruct Hst2 as [_ Hr2]. exists mo2. split; [exact Hr2|].
    split; [| split; symmetry; assumption].
    destruct (proj2 (lseek_res_shape _ _ _ _ _ _ Hr2)) as [->|(Fx & ->)]; [exact HAR| exact (af_with_fds RT AF Σ mo Fx HAR)]. }
  set (msS := MSsvc (mkR ra (wz (bv_unsigned sp)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 (wz 62)
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz E_LSEEK_TRAP) (wz 62) fc None m (seg_rom bsegs)).
  assert (Pm_ok : forall ms, eq msS ms -> ms_svc_pending ms = Some (wz 62) /\ areg ms 10 = wz fd
                    /\ areg ms 11 = wz off /\ areg ms 12 = wz whence /\ eq (nretA msS rsp) (nretA ms rsp)).
  { intros ms <-. split; [reflexivity|]. split; [exact HA0|]. split; [exact HA1|]. split; [exact Ha2| reflexivity]. }
  unfold cps. intros T c0 E0 Hk. subst c0.
  pose proof (lsA_entry (bv_unsigned sp) ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m) as W1.
  assert (W1' : forall ms, eq (entry_st ra (wz (bv_unsigned sp)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc E_LSEEK m) ms -> evt bsegs (eq msS) ms)
    by (intros ms <-; exact W1).
  apply (cps_realizes bsegs _ _ _ cf (asta_evt RT AF Σ F0 fs0 _ _ W1') HAS). intros c1 Hc1.
  unfold ASTA in Hc1.
  apply (ast_lseek bsegs SEGTOP_A asegs_wx asegs_below (rt_allow RT Σ) (eq msS) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           (eq (nretA msS rsp)) (fun mo => ARTM RT Σ mo /\ PMfd (m_fds mo1) (m_fs mo1) mo) fd off whence rsp
           FD3 Hwh (ASTA_PM_mat_stable RT AF Σ _ _) Pm_ok KM T c1 Hc1).
  intros c2 Hc2. change (ASTA RT Σ (PMfd (m_fds mo1) (m_fs mo1)) (eq (nretA msS rsp)) c2) in Hc2.
  unfold lexp, lst in HDX |- *. pose proof (lst_keep s fd off whence G) as GK. pose proof (lst_p s fd off whence) as GP.
  unfold lst in GK, GP.
  destruct (seek_ghost s fd off whence) as [r e'|e|] eqn:Esk.
  - (* the new offset r *)
    pose proof (seek_ghost_to_l s fd off whence r e' Esk) as Hr.
    pose proof (lseek_res_ok fd off whence (cfg_model cf) rsp mo1 r Hr HRES HDX) as ->.
    unfold msS in Hc2. unfold eff0 in Hc2. rewrite nretA_svc_l, mkR_set_a0, ls_trap_next in Hc2.
    rewrite <- (Z_to_bv_bv_unsigned r) in Hc2.
    pose proof (ls_ok (bv_unsigned sp) lo (bv_unsigned r) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8
                  s9 s10 s11 t3 t4 t5 t6 F fc m ltac:(pose proof (bv_unsigned_in_range 64 r); lia) ST MI) as W2.
    lazymatch type of W2 with evt bsegs ?Q ?X =>
      assert (W2' : forall ms, eq X ms -> evt bsegs Q ms) by (intros ms <-; exact W2) end.
    apply (cps_realizes bsegs _ _ _ c2 (asta_evt RT AF Σ (m_fds mo1) (m_fs mo1) _ _ W2') Hc2). intros c3 Hc3.
    apply Hk. exists (lres (bv_unsigned r)), (lst_of s fd e'), mo1.
    split.
    { pose proof (cl_ok_path fd off whence s (cfg_model cf) (eff0 r) mo1 G Hst) as P.
      unfold lexp, lst in P. rewrite Esk in P. exact (P HDX). }
    split; [destruct Hc3 as (_ & _ & (_ & (E1 & E2)) & _); split; cbn; [exact (eq_sym E1) | exact (eq_sym E2)]|].
    exists Σ. split; [| split; [reflexivity | split; [lia | split; [reflexivity | split; [reflexivity | split; [lia | apply live_keep_refl]]]]]].
    apply (asta_mono RT Σ (fun _ => True) _ _ c3 (asta_true RT Σ _ _ c3 Hc3)).
    intros ms (m' & RET & MU & WM & MI' & ST').
    destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    assert (EQM : forall x, m' x = m x) by (intros x; apply MU; exact I).
    assert (ART' : ART RT Σ m').
    { apply (af_frame RT AF Σ m m' (bv_unsigned sp) ART0); [lia| intros a _; apply EQM| exact WM]. }
    assert (SR : lres (bv_unsigned r) = inl (bv_unsigned r)).
    { unfold lres, sys_failed. replace ((-4095 <=? bv_unsigned r) && (bv_unsigned r <? 0)) with false; [reflexivity|].
      symmetry. apply andb_false_iff. right. apply Z.ltb_ge. pose proof (bv_unsigned_in_range 64 r). lia. }
    split.
    + unfold gz_post. rewrite <- ESP.
      exists t0', t1', t2', (wz (bv_unsigned r)), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m'.
      split; [reflexivity|]. split; [exact Hfc|].
      split; [split; [| exact (conj Htp (conj Hlive (conj Hcl (conj Hcf Hlen))))]|].
      { apply (genvA_ghost_w c s _ m' O sp tp lo); [| exact GK| exact GP].
        exact (genvA_munch c s m m' O sp tp lo [] GENV MU (fun _ _ => I) ST' MI'). }
      split.
      { apply (gframeA_ghost_l c s _ m m' sp ERRNO_IV); [| exact GP| exact GK].
        apply (gframeA_munch c s m m' sp ERRNO_IV []); [exact MU| exact WM| intros a _ _; exact I]. }
      split.
      * intros x Hx. split; [apply EQM| apply WM].
      * rewrite SR. split; [split; [reflexivity | pose proof (bv_unsigned_in_range 64 r); lia]|].
        apply (errno_munch m m' [] ERRC MU WM). first [exact I | constructor].
    + cbn [ms_mem]. split; [exact ART'|]. split; [exact MI' | exact ST'].
  - (* an error e *)
    assert (He : 1 <= e <= 4095)
      by (destruct (seek_ghost_err_l s fd off whence e Esk) as [Ee|Ee]; rewrite Ee; unfold EBADF, EINVAL; lia).
    destruct (lseek_res_err fd off whence (cfg_model cf) rsp mo1 e He HRES HDX) as [-> ->].
    unfold msS in Hc2. unfold efferr, eff0 in Hc2. rewrite nretA_svc_l, mkR_set_a0, ls_trap_next in Hc2.
    unfold errno_ret in Hc2.
    destruct ERRC as (errv & ERRV).
    assert (ERR' : rw_cells bsegs m (bv_unsigned tp + -164) [C4 errv])
      by (rewrite ETP; replace (TP_A + -164) with (TP_A - 164) by lia; exact ERRV).
    pose proof (ls_err (bv_unsigned sp) lo e ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc m errv ST LOI ltac:(ul) ltac:(lia) He ERR'
                  ltac:(rewrite ETP; unfold TP_A; lia) ltac:(rewrite ETP; unfold TP_A; lia) MI) as W2.
    lazymatch type of W2 with evt bsegs ?Q ?X =>
      assert (W2' : forall ms, eq X ms -> evt bsegs Q ms) by (intros ms <-; exact W2) end.
    apply (cps_realizes bsegs _ _ _ c2 (asta_evt RT AF Σ (m_fds (cfg_model cf)) (m_fs (cfg_model cf)) _ _ W2') Hc2).
    intros c3 Hc3.
    apply Hk. exists (lres (- e)), s, (cfg_model cf).
    split.
    { pose proof (cl_ok_path fd off whence s (cfg_model cf) (efferr e) (cfg_model cf) G Hst) as P.
      unfold lexp, lst in P. rewrite Esk in P. exact (P HDX). }
    split; [destruct Hc3 as (_ & _ & (_ & (E1 & E2)) & _); split; cbn; [exact (eq_sym E1) | exact (eq_sym E2)]|].
    exists Σ. split; [| split; [reflexivity | split; [lia | split; [reflexivity | split; [reflexivity | split; [lia | apply live_keep_refl]]]]]].
    apply (asta_mono RT Σ (fun _ => True) _ _ c3 (asta_true RT Σ _ _ c3 Hc3)).
    intros ms (m' & RET & MU & WM & MI' & ERRN & ST').
    destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite ETP in MU, ERRN.
    (* what changed: __syscall_ret's frame below sp and errno's cell *)
    assert (CH : forall a : word, outside [(bv_unsigned sp + -16, bv_unsigned sp); (TP_A + -164, TP_A + -164 + 4)]
                                    (bv_unsigned a) -> m' a = m a) by exact MU.
    assert (ART' : ART RT Σ m').
    { apply (af_frame RT AF Σ m m' (bv_unsigned sp - 16) ART0); [ul| | exact WM].
      intros a Ha. apply CH. cbn [outside]. split; [| split; [| exact I]].
      - intros Hin. apply Ha. left. ul.
      - intros Hin. apply Ha. right; left. apply errno_static. lia. }
    assert (SR : lres (- e) = inr e).
    { unfold lres, sys_failed. replace ((-4095 <=? - e) && (- e <? 0)) with true by (symmetry; apply andb_true_iff; lia).
      f_equal. lia. }
    split.
    + unfold gz_post. rewrite <- ESP.
      exists t0', t1', t2', (wz (-1)), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m'.
      split; [reflexivity|]. split; [exact Hfc|].
      split; [split; [| exact (conj Htp (conj Hlive (conj Hcl (conj Hcf Hlen))))]|].
      { apply (genvA_munch c s m m' O sp tp lo _ GENV MU); [| exact ST' | exact MI'].
        intros x Hx. pose proof (lib_rangeA x Hx) as R. pose proof (lib_errno_out x Hx) as LE.
        unfold ERRNO_IV in LE. cbn [outside] in LE |- *. split; [ul | split; [lia | exact I]]. }
      split.
      { apply (gframeA_munch c s m m' sp ERRNO_IV _ MU WM). intros a Hka Hx.
        destruct (keptA_split c s m O sp tp lo a GENV Hka) as [Hs|Hs]; unfold ERRNO_IV in Hx; cbn [outside] in Hx |- *;
          (split; [ul | split; [lia | exact I]]). }
      split.
      * intros x Hx. split; [| apply WM]. apply CH.
        destruct (outside_fp_in_w O _ Hx) as ([q k] & Hin & Hq). cbn [fst snd] in Hq.
        assert (Hiv : In (gaddr q, gaddr q + k) (fp_of gaddr O))
          by (unfold fp_of; apply in_map_iff; exists (q, k); split; [reflexivity | exact Hin]).
        rewrite Forall_forall in OW. destruct (OW _ Hiv) as (_ & _ & K3 & K4 & _). cbn [fst snd] in K3, K4.
        cbn [outside]. split; [ul|]. split; [unfold TP_A, SEGTOP_A in *; lia | exact I].
      * rewrite SR. split; [reflexivity|]. exists (wz e). replace (TP_A - 164) with (TP_A + -164) by lia. exact ERRN.
    + cbn [ms_mem]. split; [exact ART'|]. split; [exact MI' | exact ST'].
  - exfalso. unfold lguard in G. rewrite Esk in G. rewrite andb_false_r in G. discriminate.
Qed.

End LseekA.
