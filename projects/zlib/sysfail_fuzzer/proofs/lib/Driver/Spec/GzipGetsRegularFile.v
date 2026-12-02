(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysStateFacts SysStateBody GzReadFacts GzReadFuelSPf GzReadM GzGetsM
  GzipReadFileReloadModel GzipReadSmallCopyModel GzipGetsFileLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.
Module Loop := GzipGetsFileLoop.
Module File := GzipReadSmallCopyModel.
Local Notation count xs := (Z.of_nat (length xs)).

Definition ordinary_plan s := forall i, 0<=i<nthz (s_len s) K_READ ->
  0<=entry_class K_READ (nthz (nth (Z.to_nat K_READ) (s_tab s) []) i)<=2.

Definition reader fd width s :=
  ordinary_plan s /\ 0<=nthz (s_pos s) K_READ /\
  exists d, desc_of s fd=Some d /\ d_acc d<>O_WRONLY /\ 0<=d_off d /\
    Z.max (d_off d) (s_size s)+Z.min width GzReadM.GZ_LOAD_MAX<2^63.

Lemma reader_of_plan fd width s d :
  sys_wf s -> ordinary_plan s -> desc_of s fd=Some d -> d_acc d<>O_WRONLY -> 0<=d_off d ->
  Z.max (d_off d) (s_size s)+Z.min width GzReadM.GZ_LOAD_MAX<2^63 -> reader fd width s.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & positions & _) plan open access offset room.
  split;[exact plan|]. split;[|now exists d].
  unfold nthz,K_READ. destruct (s_pos s) as [|pos remaining];[reflexivity|]. exact (proj1 (Forall_inv positions)).
Qed.

Corollary reader_of_wf fd width s d :
  sys_wf s -> nthz (s_len s) K_READ=0 -> desc_of s fd=Some d -> d_acc d<>O_WRONLY -> 0<=d_off d ->
  Z.max (d_off d) (s_size s)+Z.min width GzReadM.GZ_LOAD_MAX<2^63 -> reader fd width s.
Proof.
  intros wf empty. apply reader_of_plan;[exact wf|]. unfold ordinary_plan;intros i active;lia.
Qed.

Local Lemma changed_offset s fd d off : desc_of s fd=Some d ->
  desc_of (set_slot s (fd-FD_BASE) (set_off d off)) fd=Some (set_off d off).
Proof.
  unfold desc_of. destruct ((fd<?FD_BASE)||(fd>=?FD_BASE+NFD))%bool;[discriminate|].
  destruct (d_used (fd_slot s (fd-FD_BASE))=?0) eqn:used;[discriminate|].
  intros [= <-]. unfold fd_slot,set_slot,with_fds;cbn [s_fds].
  rewrite GzReadFuelSPf.nth_set_middle.
  - change (d_used (fd_slot s (fd-FD_BASE))=?0) with (d_used (set_off (fd_slot s (fd-FD_BASE)) off)=?0) in used.
    rewrite used;reflexivity.
  - apply Nat.nle_gt;intro outside. unfold fd_slot in used. rewrite nth_overflow in used by exact outside. discriminate.
Qed.

Lemma read_at fd width s n e :
  reader fd width s -> 1<=n<=Z.min width GzReadM.GZ_LOAD_MAX ->
  let '(r,errno,bytes,next):=sys_read s e fd n false in
  0<=r<=n /\ count bytes<=r /\ errno=e /\ reader fd width next /\
  forall d, desc_of s fd=Some d -> desc_of next fd=Some (set_off d (d_off d+r)).
Proof.
  intros (plan & cursor & d & open & access & offset & room) request.
  rewrite (SysStateFacts.sys_read_class s e fd n d open access ltac:(unfold GzReadM.GZ_LOAD_MAX in *;lia) offset ltac:(lia)).
  cbv zeta. set (sy:=SysStateFacts.ticked s K_READ). set (en:=SysStateFacts.entry_of s K_READ).
  set (m:=zmin (if d_off d<?s_size s then s_size s-d_off d else 0) n).
  assert (available:0<=m<=n /\ d_off d+m<=Z.max (d_off d) (s_size s)).
  { unfold m,zmin. destruct (Z.ltb_spec (d_off d) (s_size s));[destruct (Z.ltb_spec (s_size s-d_off d) n)|destruct (Z.ltb_spec 0 n)];lia. }
  assert (active:0<=entry_class K_READ en<=2).
  { unfold en,SysStateFacts.entry_of,tick;cbn [fst].
    destruct (Z.ltb_spec (nthz (s_pos s) K_READ) (nthz (s_len s) K_READ));[apply plan;lia|].
    change (0<=0<=2);lia. }
  assert (cursor':0<=nthz (s_pos sy) K_READ).
  { change (0<=m32 (nthz (s_pos s) K_READ+1)). unfold m32;apply Z.mod_pos_bound;lia. }
  assert (same:desc_of sy fd=Some d) by (unfold sy;now rewrite SysStateFacts.desc_of_ticked).
  assert (advance:forall k,0<=k<=m ->
    let next:=set_slot sy (fd-FD_BASE) (set_off d (d_off d+k)) in
    0<=k<=n /\ count (file_copy_out sy (d_off d) k)<=k /\ e=e /\ reader fd width next /\
    forall desc,desc_of s fd=Some desc -> desc_of next fd=Some (set_off desc (d_off desc+k))).
  { intros k take next. pose proof (changed_offset sy fd d (d_off d+k) same) as moved.
    split;[lia|]. split;[pose proof (GzReadFacts.file_copy_out_len sy (d_off d) k);lia|]. split;[reflexivity|]. split.
    - split;[exact plan|]. split;[exact cursor'|]. exists (set_off d (d_off d+k)). split;[exact moved|].
      change (d_acc d<>O_WRONLY /\ 0<=d_off d+k /\ Z.max (d_off d+k) (s_size s)+Z.min width GzReadM.GZ_LOAD_MAX<2^63);intuition lia.
    - intros desc match_fd;rewrite open in match_fd;injection match_fd as <-;exact moved. }
  destruct (Z.eqb_spec (entry_class K_READ en) 1) as [short|other].
  - apply advance. destruct (Z.geb_spec m 2);[pose proof (SysStateBody.short_count_range m (entry_arg K_READ en) ltac:(lia))|];lia.
  - destruct (Z.eqb_spec (entry_class K_READ en) 2) as [eof|full].
    + split;[lia|]. split;[reflexivity|]. split;[reflexivity|]. split.
      * exact (conj plan (conj cursor' (ex_intro _ d (conj same (conj access (conj offset room)))))).
      * intros desc match_fd;rewrite open in match_fd;injection match_fd as <-.
        rewrite Z.add_0_r. destruct d;exact same.
    + assert (entry_class K_READ en=0) as cls by lia. rewrite cls;cbn [Z.eqb andb]. apply advance;lia.
Qed.

Lemma load_regular fuel fd width acc s e :
  reader fd width s -> count acc<width ->
  let '(r,bytes,next,errno):=GzLoadKitP.load_run fuel fd width acc s e in
  0<=r /\ errno=e /\ reader fd width next.
Proof.
  revert acc s e. induction fuel as [|fuel IH];intros acc s e valid short;cbn [GzLoadKitP.load_run];[auto with zarith|].
  set (n:=Z.min (width-count acc) GzReadM.GZ_LOAD_MAX).
  pose proof (read_at fd width s n e valid ltac:(unfold n,GzReadM.GZ_LOAD_MAX;lia)) as read.
  destruct (sys_read s e fd n false) as [[[r err] bytes] next]. destruct read as ([pos bound] & taken & -> & valid' & _).
  destruct (Z.leb_spec r 0);[auto|]. destruct (Z.ltb_spec (count acc+r) width);[|auto].
  apply IH;[exact valid'|rewrite length_app,Nat2Z.inj_add;lia].
Qed.

Theorem collect_done fuel left acc g sy :
  0<left<=Z.of_nat fuel -> 0<gz_size g -> gz_out g<>None -> reader (gz_fd g) (2*gz_size g) sy ->
  exists line final next, Loop.collect fuel left acc g sy=Loop.Done line final next 0 /\ reader (gz_fd g) (2*gz_size g) next.
Proof.
  revert left acc g sy. induction fuel as [|fuel IH];intros left acc g sy budget size output valid;[lia|].
  cbn [Loop.collect]. destruct (gz_out g) as [[bo oo]|];[|contradiction].
  pose proof (load_regular (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0 valid ltac:(cbn;lia)) as read.
  fold (GzipReadFileReloadModel.load g (2*gz_size g) sy) in read.
  destruct (GzipReadFileReloadModel.load g (2*gz_size g) sy) as [[[r bytes] next] err].
  destruct read as (pos & -> & valid'). unfold Loop.supplies;rewrite (proj2 (Z.ltb_ge _ _) pos).
  set (h:=File.fetched g bo oo r bytes). destruct (Z.eqb_spec (gz_have h) 0) as [empty|some];[eauto|].
  destruct (Loop.stopped left h) eqn:stop;[eauto|].
  assert (short:0<gz_have h<left).
  { unfold Loop.stopped in stop. apply Bool.orb_false_iff in stop as [smaller _]. apply Z.leb_gt in smaller.
    change (count bytes<>0) in some.
    change (0<count bytes<left). change (count bytes<left) in smaller. lia. }
  set (drained:=GzGetsM.gz_x_consume (gz_have h) h).
  assert (kept:gz_fd drained=gz_fd g /\ gz_size drained=gz_size g /\ gz_out drained<>None).
  { unfold drained,h,File.fetched,File.stored;rewrite (proj2 (Z.ltb_ge _ _) pos);destruct (r=?0);repeat split;discriminate. }
  destruct kept as (fd & capacity & allocated). rewrite <-fd,<-capacity in valid' |- *. rewrite <-capacity in size.
  apply (IH _ _ drained next);[lia|exact size|exact allocated|exact valid'].
Qed.
