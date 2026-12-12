(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWCompTop — gz_comp on the instance (gzio model side, D's write half)

    [GzWrite.gz_comp g flush]: gz_init on a fresh handle, then the direct write-out, or (after a pending reset,
    which needs input) the deflate loop, and a new member after Z_FINISH.  [mw_gz_comp]: over [GzM.MOwn.own_g] of
    the handle's blocks, with the write handle's facts [wc_ok] and the cap
    [flen + obound g + 9 * fcost flush + rsv flush <= C],
    nothing reaches [unr]; the result is 0 with no input pending, or -1 (only gz_init's allocation failure),
    [wc_ok] again, and the file plus [obound] of the result under the cap; the ghost moved only at the handle's
    fd and file ([MWMove.wmove]).
    - [obound g]: what the handle can still write with no new input: the pending output, three times the deflate
      state's budget (also while a reset is pending: gzsetparams may run deflateParams then), a fresh handle's
      [3 * HB0] (its first member), and [DW] per pending input byte and per zero of a pending seek (a direct handle
      writes its input as it is).  1.4 (O2): while a reset is pending, a flush with no input starts a new, empty
      member, so a pending reset also reserves a new member's [3 * HB0]; Z_FINISH makes that reserve ([rsv]).
      It is MHandle's section variable [obound], here defined.
    - [9 * fcost flush]: at Z_PARTIAL_FLUSH, Z_SYNC_FLUSH and Z_FULL_FLUSH, the markers deflate may write beyond its
      budget (E1's [FK] per call, at most three calls past the full rounds, weighted by 3: MWComp's [dla]).
    - [rsv flush]: 1.4, the reserve a Z_FINISH leaves for the next member ([3 * HB0]); [wcost] pays it. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWFrame MWMove MWLoops MWError MWInit MWComp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWCompTop () := KReplay.lz_vm "#$JAI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00C!t'n6GzInst4GzSt4gptrC:!t'm4GzMW9MWCompTop7!s-&5wc_okI47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!utq!vy,6g_sizeK!tI?1C!u%73not!tby8g_direc!t,p!wZ$6MWInit8init_dir!wR:x!wR/!s@$9Datatypes4list!sF4!v1&and!woq!u+/;fresh_bytesC56Stdlib6ZArith6BinInt1Z3mul!y@|want!y@@2!sD=8positive!sKI3!yqzset!{W$!vBzset_inK!t'x5gzbuf01K!zY;6option01!#4z~!#4z%6obound!t8~!t8'9comp_keep!wzy5s_ain!#6\|trm!#33+5Lists7ListDef6Forall00!~,<2le!sB>t!#4T;3nat00C!y@<length!t%<6to_nat!#8F78eq_ind_r!vQ|mod!}Vz8GZ_WRITE!t,r;GzContracts5gz_ok!t/~8!#8V$!t2~ts6msg!t0~cts6out_ok!#BU~!#BU'!wWs!#=+&Comp9src_room!#>q=bool!#F=|9fd_rangeb!|Cy4g_fdK!uSA1!#B$8or!#F6s5GzRel!#8c$live!#K8{_z!#HBz3s_zK!u,~2!u,y7g_rese!#8d85proj1!uL~!yy4!#A-4!wuz5b_pt!#;4y5g_out!#CXC2!w:=!x[z6x_hav!#<uy3g_x!#L0<pow!#J@F1!uo|next!tm=opp!#;]}7POS_MAX!z,zx_pos!#=l~in_int!|;|how!#53{star!u0}eof!zozg_past!v5|leve!#VQy:g_strategy!v:|skip!t'}eek!#30<eqb!ye}r!#N>zs_nout!t'|a!t'|7GZ_READ!t+y4zle!#U|zb_data!u-zg_!#X+s!#HR$8out_live!#Ve;3snd!#5K}th!#5K{againK!#BS63and01C4!~S&9micromega;ZifyClasses7rew_iff!#YW<of_na!#?L=max!t2B5mkrel!#DG77iff_sym!t,34Znat5Nat2Z7inj_iff!uZ82eq!uYD5mkapp!sK68ZifyInst@!uZ%_!#\:$_eq!t]>9is_nonneg!v1<8max_spec!sH<>pow_po!sp'!#QI74True!#_W=:pow!sf9!{=,:comparison!sp>7!sL%e!#S@<list02I!va5:ZM!w9,!s|$!{B$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N!tLL4!sO67EnvRing3Pol!#kE-!#og53!x\B!tV76VarMap1t03!sD@2!sD@1I!sD?!yP75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!#^I<uni!t\?4kind!vD8!t|36!sJF5!sJF3!sJF4K!v8L1!yV>5PExpr!}PF3Op2!spG5!sIE!#s4<!wQ%1!t[I3!x_<8B!uq&!sH6!}D-CZ!sT$Checker_sound!sXA=!sX0!sR6!{D&4find!u<I!vNF7!~=>N!x%8!sg26K!#9,F2!z4F7!#:_75False!#r:3!sC%6!#qR$!$+w<!#Y5+0K!#;e<!$'w89!tH$_ind!#@E<ad!#Cwzin_of!#SIo4GzMW7MWLoops8!#l5&!#AG8or!#_j96eq_sym!#j=A2!#>d<eqb_neq!uOt!#n]%4pe!#HRp!t'0zbu!#~A~!#~A&4rbu!#Jg|self!#:O<prod!#h$z9set!#K1$!#o+x3gzx00!t&y!$,d%!t+z6gzstrm00!#mh{st!#5=97and_ind!~M9or_indI!#SVsOps6gz_arg!vqq!#xw-3GS!$A<}3gfdI4ELinuxProcessSemantics?!s<25State7FdEntry00I45stdpp9bitvector;definitions2bv00C!t%J2Fs9fs_lookup!ub{5gs_fs!taN4path!v<Q9Sock!s0$00!s`StreamEnd!s`S:EventfdCtx!saS8AnonFile!yxq3GzM7MHandle4flen".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section CompTop.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).
Local Notation dblk := (dblk dblocks).

Variable dsinv : DS -> Prop.
Variable dlive : DS -> bool.
Variable dbud : DS -> Z.
Variable DK : Z.
Hypothesis DK_pos : 1 <= DK.
Variable FK : Z.
Hypothesis FK_rng : 0 <= FK <= 5.
Local Notation fcost := (fcost FK).
Hypothesis HDEF : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> defl_post dblocks dsinv dlive dbud DK FK d inb ao fl (d_deflate d inb ao fl).
Hypothesis HQUIET : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := d_deflate d inb ao fl in 0 < zlen outb < ao -> quiet d_deflate d1 fl.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.

(** A new member's budget (deflateInit2's and deflateReset's state), and what a pending input byte costs. *)
Variable HB0 : Z.
Variable DW : Z.
Hypothesis HB0_nn : 0 <= HB0.
Hypothesis DW_ge : 3 * (HB0 + DK) <= DW.
Hypothesis HRESET : forall d, dsinv d ->
  dsinv (d_reset d) /\ dlive (d_reset d) = true /\ 0 <= dbud (d_reset d) <= HB0 /\ dblk (d_reset d) = dblk d.
Hypothesis DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (d_init2 lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk d ++ X) s mo /\ (dsinv d /\ dlive d = true /\ 0 <= dbud d <= HB0)
                  | inr _ => own_g X s mo
                  end) /\ R s).

(* ------------------------------------------------------------------------- *)
(* The write handle's facts, its output bound                                *)
(* ------------------------------------------------------------------------- *)

(** The stream facts: a compressing write past gz_init holds its deflate state, which has its invariant and
    budget, and is live while no reset is pending. *)
Definition wz_ok (g : G) : Prop :=
  (comp_live g -> exists d, s_z (g_strm g) = ZDef d)
  /\ (forall d, s_z (g_strm g) = ZDef d -> dsinv d /\ 0 <= dbud d /\ (g_reset g = 0 -> dlive d = true)).

(** The last clause: gz_init sets [size] to [want] (at least 8), and nothing else changes it. *)
Definition wc_ok (g : G) : Prop :=
  g_mode g = GZ_WRITE /\ gz_ok g /\ fresh_ok g /\ msg_ok g /\ out_ok g /\ wz_ok g /\ src_room0 g
  /\ fd_rangeb (g_fd g) = true /\ (g_size g = 0 \/ g_size g = g_want g).

(** A pending seek's zeros ([GzContracts.gz_used]'s skip). *)
Definition skp (g : G) : Z := if g_seek g =? 0 then 0 else g_skip g.

Lemma skp_nn : forall g, gz_ok g -> 0 <= skp g.
Proof.
  intros g Hok. unfold skp. destruct (g_seek g =? 0); [lia|].
  destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _). lia.
Qed.

(** 1.4 (O2): a pending reset's reserve for the next member. *)
Definition rbud (g : G) : Z := if g_reset g =? 0 then 0 else 3 * HB0.

Definition obound (g : G) : Z :=
  (if g_direct g =? 0 then
     (if g_size g =? 0 then 3 * HB0
      else pend g + 3 * zbud dbud g) + rbud g + DW * s_ain (g_strm g)
   else s_ain (g_strm g)) + DW * skp g.

(** The reserve a gz_comp at [flush] may leave (Z_FINISH sets [reset]). *)
Definition rsv (flush : Z) : Z := if flush =? Z_FINISH then 3 * HB0 else 0.

Lemma rsv_nn : forall flush, 0 <= rsv flush.
Proof. intros flush. unfold rsv. destruct (flush =? Z_FINISH); lia. Qed.

Lemma rbud_nn : forall g, 0 <= rbud g.
Proof. intros g. unfold rbud. destruct (g_reset g =? 0); lia. Qed.

(** obound reads only direct, size, reset, the stream, x.next and the pending seek (for the rows that change other
    fields: gzclearerr, gzbuffer; gzseek changes the seek). *)
Lemma obound_frame : forall g g', g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
  g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> skp g' = skp g -> obound g' = obound g.
Proof.
  intros g g' Ed Es Er Est Ex Esk. unfold obound, pend, zbud, rbud. rewrite Ed, Es, Er, Est, Ex, Esk. reflexivity.
Qed.

Lemma obound_skp : forall g g', g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
  g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> obound g' + DW * skp g = obound g + DW * skp g'.
Proof. intros g g' Ed Es Er Est Ex. unfold obound, pend, zbud, rbud. rewrite Ed, Es, Er, Est, Ex. lia. Qed.

(** MApiS's [wcost]: what a write call with [k] input bytes may add beyond [obound]: [DW] per byte, and room for
    the flush markers of a gzflush at flush 1-3 (MWComp's [dla], weighted by 3). *)
Definition wcost (k : Z) : Z := DW * k + 9 * FK + 3 * HB0.   (* 1.4: + a Z_FINISH's reserve ([rsv]) *)

Lemma wcost_nn : forall k, 0 <= k -> 0 <= wcost k.
Proof. intros k Hk. unfold wcost. nia. Qed.

(** What gz_comp keeps of the handle. *)
Definition comp_keep (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_want g' = g_want g /\ g_direct g' = g_direct g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g /\ x_pos (g_x g') = x_pos (g_x g)
  /\ (g_size g <> 0 -> g_size g' = g_size g).

Lemma comp_keep_refl : forall g, comp_keep g g.
Proof. intros g. repeat split; auto. Qed.

(** The loop's handle, from the write handle's facts. *)
Lemma dl_of_wc : forall g, wc_ok g -> g_size g <> 0 -> g_direct g = 0 -> s_ain (g_strm g) < 2 ^ 31 -> dl_ok g.
Proof.
  intros g (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw) Hs Hd Ha.
  assert (Hcl : comp_live g) by (split; [exact Hs | split; [exact Hm | exact Hd]]).
  destruct (Hout Hcl) as (Hxn & Hao & Hna).
  unfold gz_ok in Hok.
  destruct Hok as (_ & _ & _ & _ & _ & Hsz & Hwant & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain & _ & _ & _ & Hol
                   & _).
  assert (Holv : out_live g) by (split; [exact Hs | right; exact Hd]).
  specialize (Hol Holv). rewrite Hm in Hol. cbn in Hol.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact Hsr | exact Hfd].
Qed.

(** The write handle's facts after the loop (and, with Z_FINISH, a pending reset). *)
Lemma wc_after_loop : forall (g1 g2 : G) d',
  wc_ok g1 -> g_size g1 <> 0 -> g_direct g1 = 0 -> dl_ok g2 -> dl_keep g1 g2 -> s_ain (g_strm g2) = 0 ->
  s_z (g_strm g2) = ZDef d' -> dsinv d' -> 0 <= dbud d' -> (g_reset g2 = 0 -> dlive d' = true) -> wc_ok g2.
Proof.
  intros g1 g2 d' (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw) Hs Hd Hdl Hk Ha Ez Hi Hb Hl.
  destruct Hk as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
                  & K20 & K21 & K22 & K23).
  pose proof Hdl as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
  split; [rewrite K4; exact Hm|].
  split.
  { unfold gz_ok in *.
    destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                     & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
    rewrite K2, K3, K4, K5, K6, K7, K8, K9, K11, K12, K13, K14, K15, K16, K17, K18, K19, K20, K21.
    rewrite K7 in D1, D2, D5. unfold in_int in *.
    (* 1.4 (gzok26): [again] as it was, or cleared by a write-out *)
    assert (Hag2 : - 2 ^ 31 <= g_again g2 < 2 ^ 31) by (destruct K23 as [E|E]; rewrite E; lia).
    repeat split; try lia; try assumption.
    intros _. rewrite D2, Hm. cbn. lia. }
  split; [split; [intros E; rewrite K7 in E; contradiction | intros E; rewrite K11 in E; contradiction]|].
  split; [unfold msg_ok; rewrite K21, K22; exact Hmsg|].
  split; [intros _; split; [lia|]; split; lia|].
  split; [split; [intros _; exists d'; exact Ez | intros d0 E0; rewrite Ez in E0; injection E0 as <-;
                  split; [exact Hi|]; split; [exact Hb | exact Hl]]|].
  split; [exact D7|].
  split; [exact D8 | rewrite K7, K8; exact Hsw].
Qed.

(** A pending reset (after Z_FINISH) keeps the facts. *)
Lemma wc_set_reset1 : forall g, wc_ok g -> wc_ok (set_reset 1 g).
Proof.
  intros g (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  split; [exact Hm|].
  split; [unfold gz_ok, in_int in *;
          destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                           & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag);
          cbn; repeat split; try assumption; lia|].
  split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|].
  split; [split; [exact Hz1 | intros d E; destruct (Hz2 d E) as (A & B & _); split; [exact A|]; split; [exact B|];
                  cbn; intros C; discriminate C]|].
  split; [exact Hsr|]. split; [exact Hfd | exact Hsw].
Qed.

(** gz_comp's pending reset: a new member's state, live, its budget at most [HB0]. *)
Lemma wc_reset_step : forall (g : G) d, wc_ok g -> s_z (g_strm g) = ZDef d ->
  wc_ok (set_reset 0 (set_z (ZDef (d_reset d)) g))
  /\ hblk (Some (set_reset 0 (set_z (ZDef (d_reset d)) g))) = hblk (Some g)
  /\ 0 <= dbud (d_reset d) <= HB0.
Proof.
  intros g d (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw) Ez.
  destruct (Hz2 d Ez) as (Hi & Hb & _). destruct (HRESET d Hi) as (Hi' & Hl' & Hb' & Hdb').
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *;
            destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                             & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag);
            cbn; repeat split; try assumption; lia|].
    split; [split; [intros E; destruct (proj1 Hfr E) as [_ Ez0]; rewrite Ez in Ez0; discriminate
                  | intros E; destruct (proj2 Hfr E) as [_ Ez0]; rewrite Ez in Ez0; discriminate]|].
    split; [exact Hmsg|]. split; [exact Hout|].
    split; [split; [intros _; exists (d_reset d); reflexivity
                  | intros d0 E0; cbn in E0; injection E0 as <-; split; [exact Hi'|]; split; [lia | intros _; exact Hl']]|].
    split; [exact Hsr|]. split; [exact Hfd | exact Hsw].
  - split; [|exact Hb']. apply hblk_same. repeat split. cbn. rewrite Ez. cbn. unfold dblk in Hdb'. unfold MHandle.dblk.
    exact Hdb'.
Qed.

Local Notation Pinit := (fun d => dsinv d /\ dlive d = true /\ 0 <= dbud d <= HB0).

Lemma ger_again_res : forall (g : G) err msg q, g_again (gz_error_res g err msg q) = g_again g.
Proof.
  intros g err msg q. unfold gz_error_res.
  destruct (g_msg g) as [[p bs]|]; destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR));
    destruct msg as [m|]; try destruct (err =? Z_MEM_ERROR); try destruct q as [q|]; reflexivity.
Qed.

(** gz_init's failure: the facts, the bound and the kept fields as they were, nothing pending. *)
Lemma wc_init_fail : forall (g g' : G), wc_ok g -> g_size g = 0 -> init_fail g g' ->
  wc_ok g' /\ obound g' = obound g /\ comp_keep g g' /\ s_ain (g_strm g') = 0 /\ g_strm g' = g_strm g.
Proof.
  intros g g' Hw Hs (g0 & q & Hg0 & ->).
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  destruct (proj1 Hfr Hs) as [Ha0 Ez0].
  (* what g0 keeps of g *)
  assert (K : g_self g0 = g_self g /\ g_x g0 = g_x g /\ g_mode g0 = g_mode g /\ g_fd g0 = g_fd g
              /\ g_path g0 = g_path g /\ g_size g0 = g_size g /\ g_want g0 = g_want g /\ g_direct g0 = g_direct g
              /\ g_how g0 = g_how g /\ g_start g0 = g_start g /\ g_eof g0 = g_eof g /\ g_past g0 = g_past g
              /\ g_level g0 = g_level g /\ g_strategy g0 = g_strategy g /\ g_reset g0 = g_reset g
              /\ g_skip g0 = g_skip g /\ g_seek g0 = g_seek g /\ g_err g0 = g_err g /\ g_msg g0 = g_msg g
              /\ g_strm g0 = g_strm g /\ (g_direct g <> 0 -> b_ptr (g_out g0) = b_ptr (g_out g))
              (* 1.4 (gzok26) *)
              /\ g_again g0 = g_again g).
  { destruct Hg0 as [->|[(pi & inb & ->)|(pi & inb & po & outb & Hd & ->)]]; cbn; repeat split; auto.
    intros E. exfalso. exact (E Hd). }
  destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
                 & K20 & K21 & K22).
  pose proof (ger_keep_res g0 Z_MEM_ERROR (Some msg_out_of_memory) q) as
    (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15 & L16 & L17 & L18 & L19 & L20 & L21
     & L22).
  destruct (ger_err g0 Z_MEM_ERROR (Some msg_out_of_memory) q) as [Herr Hmsg'].
  set (g' := gz_error_res g0 Z_MEM_ERROR (Some msg_out_of_memory) q) in *.
  assert (Ea : s_ain (g_strm g') = 0) by (rewrite L22, K20; exact Ha0).
  assert (Esz : g_size g' = 0) by (rewrite L8, K6; exact Hs).
  split.
  - split; [rewrite L5, K3; exact Hm|].
    split.
    { unfold gz_ok, in_int in *.
      destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                       & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
      rewrite L2, L3, L5, L6, L7, L8, L9, L12, L13, L14, L15, L16, L17, L18, L19, L20, L21, L22.
      rewrite K2, K3, K4, K5, K6, K7, K8, K9, K10, K11, K12, K13, K14, K15, K16, K17, K20.
      assert (Hh : 0 <= x_have (g_x g') < 2 ^ 31) by (destruct L4 as [E|E]; rewrite E; [rewrite K2|]; lia).
      assert (He : - 2 ^ 31 <= g_err g' < 2 ^ 31) by (unfold Z_MEM_ERROR in Herr; lia).
      assert (Hag' : - 2 ^ 31 <= g_again g' < 2 ^ 31) by (unfold g'; rewrite ger_again_res, K22; exact Hag).
      repeat split; try assumption; try lia.
      all: first [intros Hol; destruct Hol as [E _]; exfalso; exact (E Esz) | intros E; exfalso; exact (E Hs)]. }
    split; [split; [intros _; rewrite L22, K20; exact (conj Ha0 Ez0)
                  | intros E; rewrite L12, K8 in E; destruct (proj2 Hfr E) as [Eo Ez];
                    rewrite L22, K20; split; [rewrite L11, (K21 E); exact Eo | exact Ez]]|].
    split; [exact Hmsg'|].
    split; [intros [E _]; exfalso; exact (E Esz)|].
    split; [split; [intros [E _]; exfalso; exact (E Esz) | intros d E; rewrite L22, K20, Ez0 in E; discriminate]|].
    split; [split; [unfold in_off; rewrite L22, K20; exact (proj1 Hsr) | intros E; exfalso; exact (E Ea)]|].
    split; [rewrite L6, K4; exact Hfd | left; exact Esz].
  - split; [unfold obound, skp, rbud; rewrite L12, K8, Esz, Hs, Ea, Ha0, L19, K15, L20, L21, K16, K17; reflexivity|].
    split; [|split; [exact Ea | rewrite L22, K20; reflexivity]].
    unfold comp_keep. rewrite L1, L5, L6, L7, L9, L12, L17, L18, L20, L21, L3, K1, K3, K4, K5, K7, K8, K13, K14, K16, K17.
    rewrite K2. repeat split; auto. intros E. exfalso. exact (E Hs).
Qed.

(** gz_init's success, compressing: both buffers and the stream; its bound at most the fresh handle's [3 * HB0]. *)
Lemma wc_init_comp : forall (g g0 : G), wc_ok g -> g_size g = 0 -> g_direct g = 0 -> init_comp Pinit g g0 ->
  wc_ok g0 /\ obound g0 <= obound g /\ comp_keep g g0 /\ s_ain (g_strm g0) = 0 /\ g_size g0 <> 0
  /\ g_direct g0 = 0.
Proof.
  intros g g0 Hw Hs Hd (pi & inb & po & outb & d & (Hib & Hil) & (Hob & Hol) & (Hi & Hl & Hb) & ->).
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  destruct (proj1 Hfr Hs) as [Ha0 Ez0].
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  split.
  - split; [exact Hm|].
    split.
    { unfold gz_ok, in_int in *. cbn. rewrite Hm. cbn.
      assert (Li : zlen inb = g_want g * 2) by (unfold zlen; lia).
      assert (Lo : zlen outb = g_want g) by (unfold zlen; lia).
      repeat split; try assumption; try lia. }
    split; [split; [intros E; cbn in E; lia | intros E; cbn in E; contradiction]|].
    split; [exact Hmsg|].
    split; [intros _; cbn; lia|].
    split; [split; [intros _; exists d; reflexivity
                  | intros d0 E0; cbn in E0; injection E0 as <-; split; [exact Hi|]; split; [lia | intros _; exact Hl]]|].
    split; [split; [exact (proj1 Hsr) | intros E; cbn in E; exfalso; exact (E Ha0)]|].
    split; [exact Hfd | right; reflexivity].
  - split.
    { unfold obound, pend, zbud, skp, rbud. cbn. rewrite Hd, Hs, Ha0. cbn.
      replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
      lia. }
    split; [unfold comp_keep; cbn; repeat split; auto; intros E; exfalso; exact (E Hs)|].
    split; [cbn; exact Ha0|]. split; [cbn; lia | cbn; exact Hd].
Qed.

(** gz_init's success, direct: [in] only, nothing to write. *)
Lemma wc_init_dir : forall (g g0 : G), wc_ok g -> g_size g = 0 -> g_direct g <> 0 -> init_dir g g0 ->
  wc_ok g0 /\ obound g0 = obound g /\ comp_keep g g0 /\ s_ain (g_strm g0) = 0 /\ g_size g0 <> 0
  /\ g_direct g0 = g_direct g.
Proof.
  ltac2:(KReplay.run1z (kr_t_MWCompTop ()) [] "#4E4p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000g001MS10p,2DSp,2ISO3S11Q11g002jS12f1O1g004SS13g004mS14g005KS15Q!s_/f2O4g006hS16O3g007FS17Q13Q!sW$7_S18!sW13O4Q16O3!t/$9>!s@-4f3!ss$:_S19Q10!s%$9g00;9S1:Q14O1Q!s-&g00;YS1;g00<4S1<f0g00=XS1=g00>5S1>!tC17O4S1?g00?RS1@g00@0S1Ag00@US1BO1O1S1CO2O2!u0$1f6g00A:S1D!sm0Q!si$BYS1E!s>0g00D6S1FQ10g00ETS1GQ10f1O2f0O3S1Hf7O5O5O3O2i203inbpB0120O2i212pi!s4$1Q1;Q12f5O!s0%!v`&F6S1I!s;%If6O1O3Q!um$G`S1Jf6f5O2!sU/IMS1K!th0JiS1L!v+15O4O3!wK$!sa$!wu&Q!xI35!wp+!sG'8!sG6!s:26O4O3O2!s$'f!x4&Q!x/2!tG$<f0Q1=Q!ws39O4S1MQ!wW08Q!wR4MQ!wM2Q1Hf9!w/'!w$'!tJR:O4S1N!tJ19!tJ5N!tJ5F!u_$!xg$!un$O3f:!t[1!xO&9!xO-Q1I!s6%If:!xJ&Q1Jf:f9!xE-Q!x@/Q!x;39!x;I9!x;C9!x;6:!x;5!vaE<O4S1O!va1;!va5O!va@4!va&<!va'!t@&1!t@7=O4S1P!t@1<!t@5P!t@@5O2f1O3f=!t@%!ws&=!ws2!s6$If>!ws->f=!wsL=!wsI=!wsC=!ws6>!ws5<f3!vN7?O4!vK+;g00LFS1Q!t5$4!s7&gS1RQ16f0O2S1Sg00MCS1Tf0Q1@Q1A!s%:BO1!#6H$U!s,%V!s6%O1O2S1WO2i221c!{q$2S1Xf!v$$3g00M_S1Yg00N>S1ZQ14f4O2g00N^S1[!u57@!u5'!wJ$!x\$@!x\5!s[2AO4!xm@9O2f5O3fA!xm0A!xm2!s6$IfB!xm-BfA!xmLA!xmIA!xmCA!xm6B!xm1pB1000f0Q!xH&Xf6!vL&YQ!w+%7O2Q!w#9C!w#5C!w#DD!w#B<O2f8O3fD!w#%g00O>S1\Q11!t%DE!t%B=O2f9O3fEO5O5!sw$!x'$0!x'2!s6$IfF!x'-Ff0!x'L0!x'I0!x'C0!x'6F!x'1i232g0!|9$3fCQ12fEO!#>T/O\S1]!si4g00Q9S1^O!#>b%RXS1_!sL4!sB%T9S1`!sB:U]S1a!sB:W?S1b!sB:XaS1cfF!ty$g00ZJS1d!sN0!vX%3g00[lS1eg00\LS1fg00]nS1g!v251g00_IS1h!yG$_iS1i!w=:FO4S1j!we&!sH%j!y_4!w,2!s$%!yD%!zCDG!zCB?O2f;O3fGO5O5S1k!z;1Q!s7%IfG!z<-GQ1k!z=KQ1k!z>H!sN$!z?@!sH&8!uU4!#942!sc%!y}2HO4Q!yx&Q!ys3I!xw$Q!yn3!s='a!s=9b!s=9cfI!va&!yZ/I!yZ'Q1eQ1fQ!yK3IO4O1Q1hO3Q!yA<IO4S1l!yA0l!x]4I!yA<!uk2J!uk9J!uk9J!uk9!s='cfJ!uk6J!ukBJ!ukFJO4S1m!uk0m!uk4J!uk5!tG$!|+EK!|+BCO2f?O3fK!|+%n!|+3!s7$IfK!|+-KQ1n!|+Mn!|+Jn!|+Dn!|+6K!|+5!xu2L!xu9M!xu9M!xu9!s='cfM!xu6M!xuBM!xuFMO4S1o!xu0o!x;4M!xu:!uR2N!uR9N!uR9!s='cfN!uR6N!uRBN!uRFNO4S1p!uR0p!uR4N!uR3!tE$!{GEO!{GBGO2fCO3fO!{G%q!{G3!s7$IfO!{G-OQ1q!{GMq!{GJq!{GDq!{G6O!{G5!x\2P!x\9Q!x\9!s='cfQ!x\6Q!x\BQ!x\FQO4S1r!x\0r!w|4Q!x\8!u92R!u99!s='cfR!u96R!u9BR!u9FRO4S1s!u90s!u94R!u91!zmJS!zmBKO2fGO3fS!zm%t!zm3!s7$IfS!zm-SQ1t!zmMt!zmJt!zmDt!zm6S!zm5!xC2T!xC9U!xC+U!xC6U!xCBU!xCFUO4S1u!xC0u!we4U!xC6!tx2V!tx+V!tx6V!txBV!txFVO4S1v!tx0v!tx4V!tx/!z;JW!z;BOO2fKO3fW!z;%w!z;3!s7$IfW!z;-WQ1w!z;Mw!z;Jw!z;Dw!z;6W!z;5!x&2X!x&+Y!x&6Y!x&BY!x&FYO4S1x!x&0x!wN4Y!x&4cfZ!t_6Z!t_BZ!t_FZO4S1y!t_0y!t_4Z!t_,!yaJ[!yaBSO2fOO3f[!ya%z!ya3!s7$If[!ya-[Q1z!yaMz!yaJz!yaDz!ya6[!ya5cf\!u;$g00`CS1{!sW1]O4Q19!s7'DS!#ST$abS1|!sL,O2S1}g00c?S1~!uS=f_O4O3g00dYS2!s>/0O3S21O3i241dpB0124!#\?&!tC'Q1}Q!t&@^!vV$2!w=%p,5dsinvf1!wf&RQ16p,4dbudf!#aW$2!#f7$4g00f6S23!tx4!yq,ep,5dlivef2!zU&S24!tm%O!#^8'pB1124!{Q4^!{QB^!{QF^O4S25!{Q/25!zw4^!{QT_!{QBWO2fSO3f_!{Q$26!{Q2!s7%If_!{Q-_Q26!{QL26!{QI26!{QC!sH%8!z'6!{Q,!#b~+{!u}6!{H1!z'Da!z'+S27!zo727!zD6!z1'Q!z+3b!z+'!ymLa!ymBa!ymFaO4S28!ym08!y;4a!ym2!tS/b!tSBb!tSFbO4S29!tS09!tS4b!tS'!{@Jc!{@B[O2fWO3fc!{@%:!{@3!s7$Ifc!{@-cQ2:!{@M:!{@J:!{@D:!{@6c!#7k4!w]/d!w]Be!w]FeO4S2;!w]0;!w,4e!w]0!t=;f!t=FfO4S2<!t=0<!t=4f!t=%!xrJg!xrB_O2f[O3fg!xr%!#vv1Q!s7%Ifg!xr-gQ2!#vxKQ2!#vyH!sN$!xrB!#v{6g!xr5!wG;h!wGFiO4S2>!wG0>!vq4i!tB%g00gTS2?!sq:j!#<%'!vFGfkO4S2@!vH&S2A!sZ$!#6}12@O3g00go!s:,O2S2BO3S2C!#6$&!w%-8!t`9!xQ'g00iLS2DQ10O1g00inS2E!$/r$kJS2F!to4!uj$lfS2G!sY$O3Q!tE,fI!z%%!ucHjO4S2H!y,+!u`6HO3Q2B!{N'2AQ2C!{WJl!{WBdO2f`O3fl!{W%I!{W3!s7$Ifl!{W-lQ2I!{WMI!{WJI!{WDI!{W6l!{W8!w6Bm!ta-!#=lD!#fQ$2B!z'$mH!{F:o!{FQpO4S2J!xa?J!tC&S2K!{2Eo!{22Q!{,&Q!{$$Q!z{3pO4O2Q!zv+S2LQ!t4,fNfk!zy+!snAo!sn1!vlGo!vl+!{2&LQ2K!{2Jq!{2BiO2feO3fq!{2%M!{23!s7$Ifq!{2-qQ2M!{2MM!{2JM!{2DM!{26q!{27!wGAr!wGUs!wG+fW!#mU3t!xg&!#M2%g00mcS2Ng00o@S2O!sS1uO4S2PO1S2QO2Q1TQ2Qg010ZS2RQ1CQ1@g0117S2SQ!s%+!$0k'2TO1S2UO1S2VO2S2W!#>o'!tI+11\S2XQ!t0%YO2Q1RQ2YQ1=!t'$5!tZ6ZO2S2[!sp0g0139S2\g013VS2]O1g0159S2^!t#&_!t#&_Q2]!s`&g016US2`!#yk3!t3$a!yl%2`!#<@3u!#<@$!u:,Q2Z!v7&ZQ!uX4@Q1!uu$b!{M4!t5$c!tf&c!$4Z?A!vv$!sn$d!$4U'!s$-S2e!tE'2`!z/4!u#+2`g0187S2f!uHBg019SS2!uo5S2h!ua&hQ!xm'Q2dO1S2iO2S2j!tU,g01;1S2k!tZ?<MS2l!sG?=jS2m!sG??HS2n!sG<!#N&3!u`7@iS2o!u`6p!u`&pQ!uM,!~E$g01BFS2q!sZ4Q1e!sE%CcS2rQ2pQ16O2Q16!xK$BO1n010!s#$20000!#3e$!u=$D@S2s!y}C!#9`?!u%$tO3S2u!u-&u!wh,1VO1S2vO2S2w!}86E\S2x!t&-!sn%y!zY&yQ!|{1!s^,G9S2z!s^4{!tN&{Q!t;'!#6?&2ag01HVS2|!#62$RQ!se0!uI3v!#7,$!~g8vO4S2}O!#S0'!tm&!t8+Z!#7?/g01J4S2~!s1%KOS30Q10g01LlS31!tD5!u+$=!x=%Q2r!#3$3vO4Q2|O2S32!xI'Q1C!xL1Q!tm$3!#=i&;g01NGS3!zO5!u%'~Q14Q!tg$!#8N3!tb432!xH'!yl4!tF3Q!$Ac,Q1T!$A^%Q1W!$I_%2S34g01OeS35Q1!$GZ'g01PBS36!zS53S37!#;`%T!u+'7O2Q2vO2!{4%Q_S3!#426!#;9&!s$K!t2$!#>nDv!#>nAnO2fjO3fvO5O5S3!$L@1Q!s7%Ifv!#>n,vQ3!$LBKQ3!$LCH!sN$!#>n@3!$LE6v!#>n4!#9o'NQ!#=D2wO4O1S3:!};%3:!#:046Q2X!s]4xO4S3;O1S3<!~U%3<!}0:!sP$=O2S3>!t#12\Q2]O1Q2^Q!sp%?!sp&?!#<b+Q!#<]5!sw$@!#<];x!#5^33=!uS&=!uS4!#<U5!t,$A!tY&AQ!#;p?x!#91-f!tVC2!tx5S3B!tj&B!#9+,2`Q!#;N2!t80l!sB>m!sB>n!sB>3!u4Do!u46C!u4&C!#;:2Q!#;52x!#;5&Q2rQ3C!#;0HQ!#;'2x!#;'P!tr$DO3S3E!tw&EQ!#:p4Q!#:k/!sV%F!xo&FQ!zu1!sY+z!sY4G!t1&G!#:f33@Q!#:aIyO4S3HO3S3I!|]:!sH$JO2S3K!#:j93=!#3;0!#8w-!#:[2y!#:[E!t@$L!#:^%M!#:^<3J!#9>03!yi5!#:YE!t`43M!#:Y<!tA3!#:Y$34Q!#:9/Q!#:42x!#:4$N!#:42N!#:4+Q3!~I7O2!s$Q!yI1!#6D4!vy$OO1S3P!z-&PQ3KO!#5};!sQ$Q!sQ&Q!#5}03L!#5i;y!#5i4J!zk&J!#5iF!tu$R!tE&R!#5i@y!#5i=y!#5iC!t8$S!tj&S!#5i@y!#5i=y!#5i=y!#5i=y!#5i=y!#5iC!u4$T!u4&T!#5iCy!#5i/T!#5iYy!#5i@!#3T$U!tc&U!#5UD!sV$V!x[&V!zM2!yV+I!sw&I!#5C4L!#5CJz!#H~=zO4S3!zX$!#5:8J!#5:Lz!#5:Ez!#Ho'X!#57=W!#57@y!#57G!t]43X!#57=W!#57Wy!#57$Y!#572Y!#57=y!#57T!t'$!#H>Dz!#H>ArO2fnO3fz!#H>$!$1z&!#H>'!s7$Ifz!#H>,zQ3Z!|i/!#H>@Z!#H>IZ!#H>CZ!#H>5z!#H>=!#8A4{O4O1S3[!|o&[!{f:{!y<%O!#8W8!s{3|!s{%\!s{&\!#Gg@|O4S3]!#8|;|!#3W45!sg6^!~`&^!#98F!sX$!#_:%3_!#98@|!#98=|!#98C!t8$`!tj&`!#98@|!#98=|!#98=|!#98=|!#98=|!#98C!u4$a!u4&a!#98C|!#98/a!#98Y|!#98@!#7]2!tr$bO3S3c!tw&c!#9LD!sV$d!xo&d!{[&3^!{J1!sa+z!sa4e!t9&e!#9f4]!#9fJ}O4S3fO3S3g!}+:!sH$hO2S3i!#9o:^!#9oL}!#9oE!t@$j!#9r%k!#9r=h!#9r@|!#9rG!t`43k!#9r=h!#9rW|!#9r$l!#9r2l!#9r=|!#9rY!#5nB}!#5n$m!z6&m!#GX1j!#5Z;}!{y43!#i?%3h!#5FF!xE$n!tE&n!#5F@}!#5F=}!#5FC!t8$o!tj&o!#5F@}!#5F=}!#5F=}!#5F=}!#5F=}!#5FC!u4$!#jW%3p!#5FC}!#5F/p!#5FY}!#5F@!#3%$q!tc&q!#52D!sV$r!x[&rQ3iO!#5&53g!sw&g!#4p4j!#4pJ~!#GX=~O4S3sO!#GX;h!#4gL~!#4gE~!#GX't!#4d=s!#4d@}!#4dG!t]43t!#4d=s!#4dW}!#4d$u!#4d2u!#4d=}!#4dR!t%$!#GVD~!#GVAvO2frO3f~!#GV$v!{3&!#GV'!s7$If~!#GV,~Q3v!|g/!#GV@v!#GVIv!#GVCv!#GV5~!#GV9!#7n<p+01@!#7q$w!|u&w!#Fa?p+01AO4S3x!#80:!sH&!~f35!sm9y!}r&y!#8JE!s[+z!ty&z!#8M?!tW0!#8P4!tv92!uC8S3!#vI%3{!#8V?!tA4l!sEAm!sEAn!sEA3!uFGo!uF9|!uF&|!#8hB!sX&!#8k,|!#8kX!y-:!|=>!t{+}O3S3~!u$&~!#9,D}O3S40!y;%40!#G9&y!#31,!sa/z!sa41!t9%41!#9G4x!#9GIp+01BO4S42O3S4!#9P9!sK+4O2S45!#9V:y!#9VK!sw&O!#9YA!tF+6!#9_$47!#9_<44!#9_?!y5+!#9bB!ti847!#9e<!tG3!#9eH!y|'3S48!#9h148!#9h<!z[+O2!s$M!{N&46!#5a>B!{Y444!yu&4!#5JI!wq$9!{5&9!#5JCB!#5J@B!#5JF!tA$!#zX%4:!#5JCB!#5J@B!#5J@B!#5J@B!#5J@B!#5JF!uF$;!uF&;!#5JFB!#5J-4;!#5J\B!#5J@!#3#$<!ti&<!#53C!sV%=!x|&=Q45O!#5'543!sw&3!#4q3!~S%!#4qIC!#G=<!sE&S4>O!#G@:44!#4hOC!#4hHC!#GF&4?!#4e=>!#4eCB!#4eJ!tf44?!#4e=>!#4eZB!#4e$@!#4e2@!#4e@B!#4eP!t&$!#GPC!w-'!#GS>zO2fvO3!sQ%5O5S4!%K|1Q!s7%I!sH%!#GY'!s5$Q4!%L+KQ4!%L,H!sN$!#G\@4!%L/5!{M+!vB,f0Q!#Fx8D!#49,!#8:5E!~I55!sK7S4!$,r%4B!#8QI!s[$C!~S&C!#8QCE!#8Q@E!#8QF!tA$D!tv&D!#8QCE!#8Q@E!#8Q@E!#8Q@E!#8Q@E!#8QF!uF$!$-'%4E!#8QFE!#8Q/E!#8Q\E!#8Q@!#6v5!t{$FO3S4!$-z%4G!#8hD!sV$H!y;&H!#7\%4B!~V-!#Fu:!sa%!#yp%4!#yp4!{q6E!#7+$!#9>IFO4S4JO3S4K!#9D<!sK$LO2S4M!#9G:B!#9GOF!#9GH!tF$N!#9J%O!#9J=L!#9JCE!#9JJ!ti44O!#9J=L!#9JZE!#9J$P!#9J2P!#9J@E!#9JT!#5h8F!{`44L!y|&L!#5QI!wd$!$0h%4Q!#5QCF!#5Q@F!#5QF!tA$R!tv&R!#5QCF!#5Q@F!#5Q@F!#5Q@F!#5Q@F!#5QF!uF$!$1r%4S!#5QFF!#5Q/S!#5Q\F!#5Q@!~r%!$1O%4T!#5:D!sV$U!x|&UQ4MO!#5254K!sw&K!#F|4N!#4dMG!#F|@GO4S4VO!#F|;L!#4[OG!#4[HG!#F|'W!#4X=V!#4XCF!#4XJ!tf44W!#4X=V!#4XZF!#4X$X!#4X2X!#4X@F!#4XN!t$$!#FzG!%_[B~O2fz!#Fz$!%_^$4!%<_&!#Fz'!s7$I!sH%!#Fz/GQ4Y!}5/!#Fz@Y!#FzIY!#FzCY!#Fz8G!#Fz7!#5k4H!~$5!{y5IO4S4!$dr%4Z!#80I!s[$!$1,%4[!#80CI!#80@I!#80F!tA$\!tv&\!#80CI!#80@I!#80@I!#80@I!#80@I!#80F!uF$]!uF&]!#80FI!#80/]!#80\I!#80@!#6U5!t{$^O3S4_!u$&_!#8GD!sV$`!y;&`!#F[&Z!~7-!#F[;!sa$!$1q%4a!#F[FI!#F[OJO4S4bO3S4c!#8{<!sK$dO2S4e!#8~:Z!#8~OJ!#8~H!tF$f!#9%%g!#9%=d!#9%CI!#9%J!ti44g!#9%=d!#9%ZI!#9%$h!#9%2h!#9%@I!#9%S!#?>'d!y[&d!#50I!wC$i!zs&i!#50CJ!#50@J!#50F!tA$j!tv&j!#50CJ!#50@J!#50@J!#50@J!#50@J!#50F!uF$k!uF&k!#50FJ!#50/k!#50\J!#50@!~Q%l!ti&l!#4qD!sV$!$5H%4mQ4eO!#4i54!$=Q%4c!#F:4f!#4CMK!#F:@KO4S4nO!#F:;d!#4:OK!#4:HK!#F:'o!#47=n!#47CJ!#47J!tf44o!#47=n!#47ZJ!#47$p!#472p!#47@J!#47L!s~$!#F8G!%ugAp+01CO2f~!#F;$!%um$4!%mL2!s7%I!sH%!#F;/KQ4!%mRL4!%mRI4!%mRC4q!#F;8KO!$OH;!{[6LO4S4r!|n&r!#7jIMO4S4s!}l&s!#7jCM!#7j@M!#7jF!tA$t!tv&t!#7jCM!#7j@M!#7j@M!#7j@M!#7j@M!#7jF!uF$!%$[%4u!#7jFM!#7j/u!#7j\M!#7j@!#675!t{$vO3S4w!u$&w!#8%D!sV$x!y;&x!#6u<!t'$!$,_F!sx%z!tP&z!#F3FM!#F3ONO4S4{O3S4|!t}=!sK$}O2S4~!#8w:!$,sPN!#8wHNO4S50!#8z$51!#8z=}!#8zCM!#8zJ!ti451!#8z=}!#8zZMO4O3S52!#8z152!#8z@M!#8zQ!#5#=!v{$3!zj%53!#5#CN!#5#@N!#5#F!tA$!$-u%54!#5#CN!#5#@N!#5#@N!#5#@N!#5#@N!#5#F!uF$5!uF&5!#5#FN!#5#-55!#5#\N!#5#@!~1$56!ti&6!#4hD!sV$7!x|&7Q4~O!#4I54!$>,%4|!#473!}]%!#3{IO!#Ek@OO4S58O!#Ek;}!#3rOO!#3rHO!#Ek&59!#3o<!td$!#3o@N!#3oJ!tf459!#3o<!tG3!#3oLN!#3o$:!#3o2:!#3o@N!#3oJ!s|$!#EiGO!#EiDGO2p+01C!#El$!&4:$5;!{O&!#El&!s7%I!sH%!#El/OQ5;O!#ElJ5;!#ElH5;!#ElB!sH%8!{M9!vH,!$M^+!#767PO4S5!%6j%5<!#76CQ!#76@Q!#76FQO4S5!%6:%5=!#76CQ!#76@Q!#76@Q!#76@Q!#76@Q!#76F!uF$>!uF&>!#76FQ!#76/>!#76\Q!#76@!#5[5!t{$?O3S5@!u$&@!#7MC!sV%!%:Z%5A!#6A<!t'$!$'yF!sx%!%84%5C!#E7FQ!#E7ORO4S5DO3S5E!t}=!sK$FO2S5G!#8C95!$'yPR!#8CH!tF$H!#8F%I!#8F=F!#8FCQ!#8FJ!ti45I!#8F=F!#8FZQ!#8F$J!#8F2J!#8F@Q!#8FN!#4H8R!#4H@R!#4HF!w_$!#}U%5K!#4HCR!#4H@R!#4H@R!#4H@R!#4H@R!#4HF!uF$!$-q%5L!#4HFR!#4H/L!#4H\R!#4H@!}R%M!ti&M!#41D!sV$N!#41%NQ5GO!#3j55!$;h%5E!#DX4H!#3DMS!#DX@SO4S5OO!#DX:5F!#3;OS!#3;HS!#DX'P!#38=O!#38CR!#38J!tf45P!#38=O!#38ZR!#38$Q!#382Q!#38@R!#38H!sz$!#DVGS!#DVDK!#DV$G!#DV$!&I{$5!&LU&!#DV'!s7$I!sH%!#DV/SQ5RO!#DVKR!#DVIR!#DVCR!#DV8S!$&Y7!sN5T!#6W@U!#6WFUO4S5!$7j%5S!#6WCU!#6W@U!#6W@U!#6W@U!#6W@U!#6WF!uF$!$8G%5T!#6WFU!#6W/T!#6W\U!#6W@!#4|5!t{$UO3S5V!u$&V!#6nD!sV$W!#6n%W!#5b<!t'$X!|{-!#Cy;!sx$Y!tP&Y!#CyFU!#CyOVO4S5ZO3S5[!t}=!sK$\O2S5]!#7d:X!#7dOV!#7dH!tF$^!#7g%_!#7g=\!#7gCU!#7gJ!ti45_!#7g=\!#7gZU!#7g$`!#7g2`!#7g@U!#7gL!#4#8V!#4#F!w>$!$0L%5a!#4#CV!#4#@V!#4#@V!#4#@V!#4#@V!#4#F!uF$b!uF&b!#4#FV!#4#/b!#4#\V!#4#@!}1%!#~~%5!%=QD!sV%!%=Q%5dQ5]O!#CX6[!sw&[!#CX4^!~{NW!#CX@WO4S5eO!#CX;\!~rPW!~rIW!#CX'f!~o>e!~oDV!~oK!tf45f!~o>e!~o[V!~o%g!~o3g!~oAV!~oG!sx$!#CVGW!#CVDO!#CV$K!#CV$!&_>$5hO!#CV1!s7$I!sH%!#CV/WQ5hO!#CVKh!#CVIh!#CVCh!#CV8W!#CV6!#665X!#66FYO4S5i!}2&i!#66CY!#66@Y!#66@Y!#66@Y!#66@Y!#66F!uF$!$9O%5j!#66FY!#66/j!#66\Y!#C7S!t{$kO3S5!$7F%5!$7FD!sV%!$7F%5m!#5A<!t'$n!|\-!#C7;!sx$!%D1%5o!#C7FY!#C7OZO4S5pO3S5q!t}=!sK$rO2S5s!#7C:n!#7COZ!#7CH!tF$t!#7F%u!#7F=r!#7FCY!#7FJ!ti45u!#7F=r!#7FZY!#7F$v!#7F2v!#7F@Y!#7FK!#3^=!vu$!$-Y%5w!#3^CZ!#3^@Z!#3^@Z!#3^@Z!#3^@Z!#3^F!uF$x!uF&x!#3^FZ!#3^/x!#3^\Z!#BnA!|h$!%?H%5y!#3GD!sV$!%?C%5zQ5sO!#Bn6!%L-%5q!#Bn4t!~ZN[!#Bn@[O4S5{O!#Bn;r!~QP[!~QI[!#Bn'|!~N>{!~NDZ!~NK!tf45|!~N>{!~N[Z!~N%}!~N3}!~NAZ!~NE!sv$!#BlG[!#BlDS!#Bl$O!#Bl$!&tI$5~O!#Bl1!s7$I!sH%!#Bl/[Q5~O!#BlK~!#BlI~!#BlC~!#Bl8[O!%l+<!#5m4\O4S6!{L$TQ60!#5mC]!#5m@]!#5m@]!#5m@]!#5m@]!#5mF]O4S6!%Dw%61!#5mF]!#5m-61!#5m\]!#BMS!t{$2O3S6!%9-%63!#6+C!sV%4!#6+$64!#4x<!t'$5!|=-!#BM:!sx%!$5R%66!#BMF]!#BMO^O4S67O3S68!t}=!sK$9O2S6:!#6z965!#6zO^!#6zH!tF$;!#6}$6<!#6}<69!#6}C]!#6}J!ti46<!#6}<!tG3!#6}L]O4O3S6=!#6}16=!#6}@]!#6}H!#3#8^!#3#@^!#3#@^!#3#@^!#3#@^!#3#F!x^$!$/Z%6!$/ZG^!#3#/!$/Z]^!#3#@!|1%?!ti&?!~hE!sV$@!~h&@Q6:O!~I668!sw&8!~74!{]%!}{J_!#An@_O4S6AO!#An:69!}rP_!}rI_!#An&6B!}o>A!}oD^!}oK!tf46B!}o>A!}o[^!}o%C!}o3C!}oA^!}oC!st$!#AlG_!#AlDW!#Al$S!#Al$!'-d$6DO!#Al0!s7%I!sH%!#Al/_Q6DO!#AlJ6D!#AlH6D!#AlB!sH%8!{E9!vH,!#]Z%!#564`!#56@a!#56@a!#56@a!#56@a!#56FaO4S6!$,d%6!%BNGa!#56/!%BN]a!#A7S!t{$FO3S6!%BN%6!%BND!sV%!%BN%6H!#4A<!t'$I!{`-!#A7;!sx$!&D/%6J!#A7Fa!#A7ObO4S6KO3S6L!t}=!sK$MO2S6N!#6C:I!#6COb!#6CH!tF$O!#6F%!$1X=6M!#6FCa!#6FJ!ti46!$1X=!tG3!#6FLa!#6F$!$1X26!$1XAa!#6FF!~^9b!~^Ab!~^Ab!~^Ab!~^G!x=$!%A{%6R!~^Gb!~^0R!~^]b!#@nA!{h$!$0Z%6S!~GE!sV$T!~G&TQ6NO!#@n6!$>d%6L!#@n4O!}ZNc!#@n@cO4S6UO!#@n;M!}QPc!}QIc!#@n'V!}N>U!}NDb!}NK!tf46V!}N>U!}N[b!}N%W!}N3W!}NAb!}NA!sr$!#@lGc!#@lD[!#@l$W!#@l$!'@8$6XO!#@l1!s7$I!sH%!#@l/cQ6XO!#@lKX!#@lIX!#@lCX!#@l8c!#@l7!#4m4d!#4m@e!#4m@e!#4m@e!#4mFeO4S6!$6j%6Y!#4mFe!#4m/Y!#4m\e!#@MS!t{$ZO3S6!$+[%6[!#5+D!sV$!&K_%6\!#3x<!t'$]!{A-!#@M;!sx$!&KD%6^!#@MFe!#@MOfO4S6_O3S6`!t}=!sK$aO2S6b!#5z:]!#5zOf!#5zH!tF$c!#5}%d!#5}=a!#5}Ce!#5}J!ti46d!#5}=a!#5}Ze!#5}$e!#5}2e!#5}@e!#5}D!~=9f!~=Af!~=Af!~=G!wt$f!zi&f!~=Gf!~=0f!~=]f!#@+A!{G$!&?z%6g!}~E!sV$h!}~&hQ6bO!#@+6!&T#%6`!#@+4c!}9Ng!#@+@gO4S6iO!#@+;a!}0Pg!}0Ig!#@+'j!},>i!},Df!},K!tf46j!},>i!},[f!},%k!},3k!},Af!},?!sp$!#@&Gg!#@&D_!#@&$[!#@&$!'SH$6lO!#@&1!s7$I!sH%!#@&/gQ6lO!#@&Kl!#@&Il!#@&Cl!#@&8g!#@&7!#4L4h!#4L@i!#4L@i!#4LFiO4S6m!}h&m!#4LFi!#4L/m!#4L\i!#?cS!t{$nO3S6!$5@%6o!#4cD!sV$p!#4c%p!#3W<!t'$q!zz-!#?c;!sx$!%=s%6r!#?cFi!#?cOjO4S6sO3S6t!t}=!sK$uO2S6v!#5Y:q!#5YOj!#5YH!tF$w!#5\%x!#5\=u!#5\Ci!#5\J!ti46x!#5\=u!#5\Zi!#5\$y!#5\2y!#5\@i!#5\B!}t9j!}tAj!}tG!wS$!%=Q%6z!}tGj!}t0z!}t]j!#?BA!z~$!&KR%6{!}]E!sV$|!}]&|Q6vO!#?B6!%F%%6t!#?B4w!|pNk!#?B@kO4S6!'Co<6u!|gPk!|gIk!#?B'~!|d>!%?mDj!|dK!tf46~!|d>!%?m[j!|d$70!|d270!|dAj!|d=!sn$!#?@Gk!#?@Dc!#?@$_!#?@$kO5O5S71!#?@1!s7%I!sH%!#?@/kQ71O!#?@J71!#?@H71!#?@B!sH%8!{?9!vH,!#?@%!#4'4l!#4'@m!#4'FmO4S7!wU$TQ72!#4'Fm!#4'-72!#4'\m!#>yS!t{$3O3S7!%DK%74!#4BC!sV%5!#4B$75!#36<!t'$6!z[-!#>y:!sx%7!tP&7!#>yFm!#>yOnO4S78O3S79!t}=!sK$:O2S7;!#58976!#58On!#58H!tF$<!#5;$7=!#5;<7:!#5;Cm!#5;J!ti47=!#5;<!tG3!#5;Lm!#5;$>!#5;2>!#5;@m!#5;@!}S9n!}SG!w2$!$0#%7?!}SGn!}S0?!}S]n!}SA!z]%!%:/%7!%:/D!sV%!%:/%7AQ7;!|u779!sw&9!|c4!z1%!|OJo!#>X@oO4S7BO!#>X:7:!|FPo!|FIo!#>X&7C!|C>B!|CDn!|CK!tf47C!|C>B!|C[n!|C%D!|C3D!|CAn!|C;!sl$!#>VGo!#>VDg!#>V$c!#>V$o!#>V$E!#>V2E!#>V'o!#>V0oQ7EO!#>VKE!#>VIE!#>VCE!#>V8o!#>V7!y9420!#3bE21O4S7F!|~&F!#3bE21!#3b/F!#3b[21!#>7R!t{%GO3S7H!u$&H!#3yD!sV$I!#3y%I!~m<!t'%J!z<-!#>7;!sx$!%?T%7K!#>7E!vR$!#4fK22O4S7LO3S7M!t}=!sK$NO2S7O!#4o:J!#4oN22!#4oG!tF%P!#4r%Q!#4r=N!#4rB!y`%!#4rE!ti57Q!#4r=N!#4rY!zO$3S7R!#4r2R!#4r?!{-%O!#4r:!}2>!vi$!$,#%7!&GGF22!}20!&GG\!vp$!#=n>!z<$!%5~%7!&GGD!sV%!&GG%7UQ7O!|T77!%De%7M!#=n4P!|-N3!#=n?23O4S7!&GG<7N!{}P3!{}I3!#=n'!&GG=7!&GGC!xP%!{zG!tf47!&GG=7!&GGZ!y?$3S7!&GG27!&GG@!yv%!{x:!#=lF!vn$!#=lAk!#=l$gO3!sW%5O5S7!&G727!&G7'23!#=l/23Q7!&G7L7!&G7I7!&G7C7!&G78!{;%!vH,!$c>/!#3A44O4S7!&Fp%7Z!#3AF5!#3A-!sx6!,F=%!#3UX5!#=aS5O4S7[O3S7!&G6%7\!#3lD!sV$]!#3l%]!~`=!t'$!'JjF!sx%!&D>%7_!#=aF5!#=aO6O4S7`O3S7a!t}=!sK$bO2S7c!#4b:^!#4bO6!#4bH!tF$d!#4e%e!#4e=b!#4eC5!#4eJ!ti47e!#4e=b!#4eZ5!#4e$f!#4e2f!#4e@5!#4e=!|g;6!|gB6!|g_6!#=>A!yq$!$'|%7!$'|D!sV%!$'|%7hQ7c!|177!%BV%7!&K|4!yE%!{cJ7!#=>@7O4S7!$'|<7b!{ZP7!{ZI7!#=>'!$'|=7!$'|C!xD%!{WG!tf47!$'|=7!$'|Z!+cT$S7!$'|27!$'|@!yv%!{U8!#=<G7!#=<Do!#=<$k!#=<$7!#=<$!$'t27!$'t'27!#=<07Q7!$'tL7!$'tI7!$'tC7!$'t8!{9%!vH,!+On'!~v68!~vB8!~v_9!#<_S9O4S7mO3S7n!~<&n!#35D!sV$o!#35%o!~%=!t'$p!yT-!#<_;!sx$!%-J%7q!#<_F9!#<_O:O4S7rO3S7s!t}=!sK$tO2S7u!#4':p!#4'O:!#4'H!tF$v!#4-%w!#4-=t!#4-C9!#4-J!ti47w!#4-=t!#4-Z9!#4-$x!#4-2x!#4-@9!#4-:!{]9:!#;UA!xg$!%69%7!%69D!sV%!%69%7zQ7u!{#77s!sw&s!#;U4v!zYN;!#;U@;O4S7!%69<7t!zPP;!zPI;!#;U'!%69=7!%69C!+m?$!zMG!tf47!%69=7!%69Z!+oi$S7!%6927!%69@!yv%O!#;SY;!#;SC23!#;S$o!#;S$;!#;S$!%6%27!%6%'2;!#;S0;Q7!%6%L7!%6%I7!%6%C7!%6%8!{7%O!#;S-!}l9<!#:KS=O4S80O3S8!%4:%81!~'D!sV%!sI$RQ82!|w=!t'$3O!#:KD!sx%!$#J%84!#:KF=!#:KO>O4S85O3S86!t}=!sK$7O2S88!~y:83!~yP>!~yI!tF$9!~|%8:!~|=87!~|D=!~|K!ti48:!~|=!tG3!~|M=!~|$8;!~|28;!~|A=!~|:!{<8!xF%!'M8%8!'M8D!sV%!'M8%8=Q88!z^78!%9^%8!%9^4!wr%!z8J?!#:&@?O4S8!'M8<87!z/P?!z/I?!#:&&8!'M8=8!'M8C2>!z+K!tf48!'M8=8!'M8Z!{;$3S8!'M828!'M8@!s]$1O!#:$W?!#:$D7O2p+023!#:$$?O5O5S8!'Lx28!'Lx'2?!#:$0?Q8!'LxL8!'LxI8!'LxC8!'Lx8!{5%O!#:$-1!#9aJ@!wd%!'LI%8B!}_D!sj6AO4S8CO3S8D!}v&D!|j=!sS$EO!#9uE!sx$!#}2%8F!#9uFA!#9uOBO4S8GO3S8!%+u<!sK%IO2S8J!~l;E!~lP!'fhH!tF%K!~o&L!~o>I!~oD!'fhJ!ti58L!~o>I!~o[!'fh$8M!~o3M!~oAA!~o8!#9C8!xD$!&;|%8NQ8J!z+78!$%|%8H!#9C4K!y^N!'_U@2CO4S8!&;|<8!%1MO2!'_UH2!'_U'8!%1J=8!&;|C2!'_UJ!tf58!%1J=8!&;|Z!za$3S8!%1J28!%1J@2!'_U1!sb$!#9AGC!#9AD;!#9A$7!#9A$!'_;$8!&;d28!&;d'2!'_;02CQ8!&;dL8!&;dI8!&;dC8!&;d82C!#9A<!#8UBD!wb%S!},&S!{y=D!yC%O!#8O@!t16!'Rx$8!$&x%8T!#8cF!'XBO2!'FP$8U!u3=FO4S8!$&><!sX6!$:I3!~BB!'XPH!tW%W!~E&!+Sn=8!$&UD!'XPJ!ti58!+St=8!$&U[!xV&!+Sw28Y!~EAE!~E6!#8?-!+ZU%8U!#8?4W!y:N!'Pp@2GO4S8Z!y7<8V!x{P!'PpH2!'Pp'8[!xx>Z!xxD!'PpJ!tf58[!xx>Z!xx[!}F&\!xx3\!xxA!'Pp/!s`$!#8=GG!#8=D?!#8=$;!#8=$!'PV$8]!#8=2]!#8='!'PV02GQ8]!#8=L]!#8=I]!#8=C]!#8=8G!#8=7!#75JH!wc%!%3C%8!%3CF2H!#75OI!|yAIO4S8_!|y=_!|yP!'HkH2J!|y+`!|y=!t{6JO4S8!%3NC2!'I#J!t}58`!}8>!%3NZ!wI%S8b!}83b!}8AI!}84!w\+!%,fO2!'@5H2!'@5'8c!w\PKO4S8!'M]C2!'@LJ!t}58c!w\>!'M]Z!xk$3S8!%8+28!%8+@2!'@L,!#5lL!'@+D2C!#5l$?!#5l$!'@/$8f!#5l2f!#5l'!'@/02KQ8f!#5lLf!#5lIf!#5lCf!#5l8!'@/5!#Ce=L!#CeQM!{7I!'8h%2!{4P!t&%!{1A!'6[J2!'8FH2N!tw+!{M;!tw6N!tw3!{aM!'73$8!&H628!&H6@2M!{a1!v76!'+{J2!'-cH2O!v7WO!v7]!',S$8!'YQ28!'YQ@2!',S'!~pM!',3D2!',3$2!',3$2!',3$8i!~p3i!~p+!',302OQ8i!~pMi!~pJi!~pDi!~p9!',34!yV6P!yVKQ!yVIQ!yVWQ!yV]!&zc$8j!yV3j!yVAQ!yV0!t<L!&og$8!$<a28!$<aA!&og%!zjM!&oGD2!&oG$2!&oG$2!&oG$8!$<S28!$<S+!&oG02SQ8!$<SL8!$<SI8!$<SC8!$<S9!-:M5!w[LT!sb$!wX1!s[D!-9V%!w|?U!w|-!s~LV!s~E!&`'+!xzH!&XkD2!&Xk$2!&Xk$2!&Xk$8m!xz3m!xz+!&Xk02WQ8m!xzMm!xzJm!xzDm!xz9!-945!wELX!wEEYO!,Py$S=S8n!wJJZO4S8o!wMCR!wM%N!wM%Z!wM%p!wM3p!wM+ZO1O3S8q!wP,ZQ8pO2S8r!wSKpO4S8sO3S8!$8z$S8u!w\A!sW$!-@a$S8wO1S8x!we;!sQ$y!wh7!v,$zO3S8{O2S8|O2S8}O2S8~O2Q8n!sw']!sw690!-^[:!sF&!vL%`!sA7!za%a!sA7!sw%b!sA7!-?O%!w?$S95!s4$d!sL13S96!w8'!,zp6!sp&7O!-6K%98Q1iQ8w!u_&8!-DC3!sW&9O3S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9A!yO%AQ8nQ91Q9AQ1\!v`$^!s+$!#X+-N!+j752[O4S9BO1S9CO2S9DQ1TQ9CQ2WO2S9EO2S9F!sl1XQ!sU%GO2S9HQ1RQ9G!#WX&>!t,9IO2S9JO2S9KO2S9L!sw,!+k{,!s|%MO2S9N!s|$MQ2]O2S9OO2S9P!sZ1WO1S9Qf0O2S9RQ1Tf0!u$&S!#4;%!sP$9Q!++R5!ta%TO2S9U!uc$T!sa&VO2S9W!uc0!u0%X!sM$I!sM&YO2S9Z!t]-b!sM&[!tA$IQ2eO2S9\O2S9]!tZ18!tZ9^O2S9_!t3$!,4|$S9`O2S9a!sd0!&fa4!sd%bO2S9c!sd$b!sd&dO2S9e!w}1!u~:fO2S9g!sd$!%b?$S9hO2S9i!tJ1k!sd9!sV$k!sd$j!tJ&lO2S9m!sd1l!sd9nO2S9o!sd$n!sd&pO2S9q!sd1m!sd9rO2S9s!sd$!'jD$S9tO2S9u!sd1n!sd9vO2S9w!sd$v!sd&xO2S9y!sd13!sd9zO2S9{!sd$z!sd&|O2S9}!w:1o!sd9~O2S:0!sd$~!w:%:1O2S:!#<5,!$Uw5[O4S:3!#Gg+9~Q!$UfAS:4!uD1s!s{95O2S:6Q1TQ:5!uD%:7O2S:8!uD0!$0$B!sq$9O3S::O2S:;!sv$:Q2wO2S:<O2S:=!v<1!#v]-!s_%>O2S:?Q1RQ:>Q9JO2S:@O2S:A!s_'!sb+z!sb4BO2S:C!tC$!$1K$S:DO2S:E!#:o'f!'[K$S:FO!#ebG\O4S:GO3!#53<!sH$HO2S:IO2S:J!#ek79!$%#&S:K!xL'~Q14p+02PO2S:L!#M--f1!#`d$:!,X8=:H!#XB?!#?{39I!#?dB!&Z2$2!&Z2$2!&Z2$:NO4S:O!u%/!#OH<\!#OH$S:P!uC,:!,Y0=!u93!#I$L[O4O3S:QO3S:R!sa$!#Cg&:!$%K&S:S!{[,3!#6s8:TO2S:U!yF$!#8O%:VO2S:!s0$XO2S:Y!#Dv+!s$Gi251zpB0125g01SXS:Z!vZ$!/+@%p+02NO2S:[!/+F%8oQ1CO2S:\O1S:]O!-:&%g01T?S:^Q:[O1S:_g01T_S:`Q16Q:\O2O3S:ag01U<S:b!t+$!#T3$YO1Q:^!sj%O1!s?$Yg01Ua!x/&:^f1!sI$f!-&r+Yf1f0O3g01V>!s1$2O3i261y!u=$6i271x!s1$7S:cQ:[Q!t]$VaS:d!sy$_O2Q:]!s1$`!,q_%!sU'eQ:\O1g01W;S:f!ts$!ty%4!uu$4f!/&_$7Q:^Q:eg01W`S:gQ:\!s%$!t,%\O2O<O<p!#~:%:hQ!up$XMS:ip,5gfuel!~%%16Q:^!s9,O2S:jQ:i!w@,!|w$kO1S:l!sV+Q!s7%mO2S:ng01Y2S:oQ1!$Mr$!~K5]O4S:p!wz&qO2S:rQ1!#;m$T!sw$qO!-La&!wt&!sK$sQ:qO!-CP&RQ:q!#7\%!sO%!-hn$O!|I$t!s^&!tM9^O4S:u!tM&!{K$w!yD%YTS:xQ1CQ2iO2S:y!t]&!sO%z!#6/&!&}z%16Q2j!#sD&S:{!s/'|!#83&!s\$}g01Z<S:~g01ZXS;0!t,%f1O3pB0000i282Ha!x0$8S;1Q:}Q:~!t9'!t-+pB1!sF$2Q!to&vO2S;3Q!td,v!td,w!td+;!-O~%S;5!t#&!tO&v!tO,!tI'6!tI1w!tI37!tI&1@Q1AQ2!/;B$;8O2S;9!tV,;8!tV,RQ1C!s7$S;!&^Y'S;;!s/'<!ta0;8!ta5=!ta0!sk,!ta'>!v+'VO2S;?!v+-V!tT,W!tI,@!s/'A!v+1V!tI5B!v+1W!tI3Cf1Q:dg01[<S;Dg01[b!xc'O2Q:zeS;EO1S;FQ;@f4Q!s3%GQ;;f7!s3&HQ;4f:!s3&IQ:{p-0!s%%!~;'4g01\CS;Jg01\cS;Kg01]OS;Lg01^;S;M!sI%^dS;N!s1%_MS;OQ!s%$g01_lS;P!wm%QO1S;RO2S;Sg01`KS;T!sX%a!t9%CO2S;UQ!sn$!sf$P!~Y$;VO3S;WO3g01a]S;XO2S;YQ;JQ;KQ!s/,LQ!tZ$Q;S!s/'!sn%QO2S;Z!s4'PO2S;[O3O3Q;XO2!sc2g01bIS;\!s1%c2!s-&!-8`%2S;]Q;SO3S;^!t2'\!s+$]Q;ZO3S;_Q;[O3S;`!t,&g01d1S;aQ;KO1O3!s$%Q1:!s6$g01dQS;b!sh$!s+9g01doS;cQ14f3O2S;df3g01eMS;eQ14O1O4S;ff3Q!s5+!s202!s2-1!s2,g01ekS;g!s5$g01fIS;hg01fmS;i!s;'gXS;jg01h7S;kQ;kg01hWS;lg01i7S;mQ!sQ&Q;jQ!sG$Q!sB%[S;n!sB:j?S;o!sB7f5O6S;pg01jcS;q!se:kGS;r!v3%l2S;s!yJ$!}'$tg01lUS;ug01m<S;v!v_$!sG%A!x&+wg01m_S;x!z',yO3S;z!v0$nBS;{O7O7Q!u69Q!tf9Q!ta$Q;zg01nbS;|Q!t-&6O2S;}O4Q;{O7Q!un:6O6S;~!tD$2GQ;kO1Q;h!tLV!ua%BO2S<0Q;uQ;t!tG'!s}C!ubW!uW$2bO2S<1Q;|Q;w!t<&S<2!u`;7O6S<3!t_/!t1?!u<&z!s~+4O8O8O8g01oI!s^,lO2S<5g01okf0f2Q:dQ1eQ1h!#<~%eg020]f0f2O2Q1hO3dg021I!we%f1O3O4S<6i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#A]$=i2>4__x3!s4$>i2?4__p!sP%?i2@4__p!sP%@i2A4__p!sP%A!#6s4!#?p$f!#Dr%f2Q1=f1!zs%<7!#?e,<7!z$$f!#qF%!sS$1f!#ix&RQ2bf3O2S<8!/KG$!sF$3Q1=f!/K:%3!#9G'!s+/12<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1R!#@d6lO4S<!,7T$S<:!t?&!-##$!#@V&=Q<9!#:A%f!s2$:^!#C^+`O2O1f>fAp+01LO9i2B7__arith!wE$Bi2C7__sat34!s7$Ci2D!s7&2!s7$Di2E!s7&0!s7$Ei2F!s7%28!s7$Fi2G!s7&7!s7$G!s='H!s=&9!s7$H!se'I!sv&1!s7$I!t5'J!s=&3!s7$J!t]'K3z26!s3$Ki2L3H!s3&Li2M5cstr!td%Mi2N4cstr!s4$Ni2O4Hil!sB%O!#Pe2NO2Q:\O3S<;eQ<;Q8nQ!#`T$!#_a$!#_3-9QQ1^O2S<<!w6$!#\n%<=O2S<>!sS$W!s+$Z!s+$]!s+$a!s+$e!s+$i!s+$m!s+$q!s+$u!s+$y!s+$}Q1;Q!#W~$!#W2$!#VR$!#U`$!#U,'!#TR,!tP$|O3S<?O1S<@Q!#S[&S<AO2S<B!sV$!#SN&:LQ:I!zR'S<C!sC$!v+'!#QA%!#SK%!#Q#-S<DQ:YO2S<EO2S<FO2S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2S<MO2S<NO2S<OO2S<PO2S<QO2S<RO2S<SO2S<TO2S<UO2S<VO2S<!vd$XO2S<Y!#iN$9DQ9EQ!#Oz4!sw$Z!#Oz%9I!}j&[O1S<\!#Oz&Q:^Q<ZO1S<]!#JB%<[O2O3S<^Q!#Ok>:cQ<ZQ<]!#Mg%<]O2Q<\Q:eQ<[O1Q!#NVDQ:gQ<[Q<[!sh'[!#NQ+GO4S<_Q<^Q!#NL/!#N71!vD$`O1S<a!#N7+<`O1O2S<bQ!#N/$:vO2S<c!#Me0v!#M<+wQ:v!#MZ-v!#MZ/w!#MZ+<d!#MZ?_O4S<e!w%&fO2S<g!sh$yQ:|Q;1Q;2Q;3Q;5Q;6Q;7Q;9Q;<Q;=Q;>Q;?Q;AQ;BQ;CQ;FQ;@Q;GQ;;Q;HQ;4Q!#G1&Q14Q!#CD%!#C<&Q!#Bl$!uf$hQ!#A{%!#<Mo}Q;|Q<0!#;B'i!#<B:3O6S<j!#<B,<iO8Q<5Q<!#3y$!#4u$:!s+$;!#:N$!#:&$S<k!#9c&;Q1Sf1O2!x;%!uM%l!#8W3?S<m!#vz%!#n37mO4S<nO1S<o!#3w%pQ<op+01eO!#5u$B!#5u$!#6:$!#6W$!s+$F!s+$G!s2-H!sD-I!sV-J!sh-K!s+$L!s+$M!s+$N!s+$OQ!{$9<aQ<bQ<cQ<dQ!y:~!y:+!y0\<j!#AOBg021hS<qg022OS<!yI%yg0232S<s!#Rq$3S<!#D/&S<u!y7/u!y7Kv!y7+f1Q!#q<$Tf1!xK&w!y77x!#>S%6Q<oO2S<y!xp~!xp>O4Q8nQ9LQ<Y!s/$HQ9K!y+~!y+8Q<kQ!|?%RQ2XQ!|$%z!#hF&5!|M9{O2S<|O2S<}Q<zp+01a!|J~!|J~!|JN!#Fq/!#Tv2T!s+$UQ;SO3!s:'Z!s/'W!#Sp$<~!#Ty,!#Sm&!#7Q+!#SV-f!#Rm:S=0!}d[2Q;p!#M{\~!#LsD|Q!#R'%y!#OK&UO2S=1O3!~>'=2!#PKa=1Q;uQ!#Qa'S=3!#NbL!tm/wO3S=4!sl&O8S=5O8!#3tG=!#ME$!#4$$!#M5$!#L|3!#L;&1O2S=6f!#>z$f5Q1R!/zC%Cf!%79'3Q14f!$36$Q1R!/w;%Cf4O2S=7!#_n'=8!#LcL!#50+zO2S=9!#Lk9mO4S=:!#Lk$=;Q<{Q=:!~%&M!~-$p+02jO!#KL$!#5e~!#5e4PQ<X!s/$NQ9!#;k~!#;k>!#B&6!}Q%cQ14f2O2S=<!}O1=!#B?ug023PS=>!{&%O2!#Wh0=?!#BL:4O6S=@!|{-=?!{EN?!{6-!{3%\f0O1f1O2!#WE$!s8$1O1f2!#fd/!zR/?!#9H%^!#9H$=A!$/w$=BQ!s1$p!'Dl$!tO$!#BM~!#BM~!#BMH!y`6!yA\=@!#5=G!y7,C!xq/C!xq[f2Q1Rf0f!$JW%Rf!xgG!$5s%=AO2S=DQ2]Q=A!xd~!xd;!#3Z$<>Q<W!s/$<Q<=!#>{~!#>{V!#>g'VQ!#l]/!#>b@!s+$=<!#jo;!sU+!s8%f3!s65dO4O4O4!#P$v!#eD%sQ14Q2TO2S=E!zT+F!#?p_!#>^?!#6$$tO2S=GQ;|Q=1!#iL'~!#?bg!#RJ'!#?_H!tT%!#S#+=H!#gC$!#?Qq2O2S=If!#WM+9Qf2O2!0CJ$!#dw$f2O3!s@&3!}s-!#?<MT!$XF6mO4S=!-^H$S=KQ=;Q=:Q=JQ1^!#?1'Yp+02T!#?1~!#?14Q:dQ;Dg0243O2!#?>%WQ<V!s/$UQ9V!#T'~!#T'~!#T'&=HQ!#YE/=H!#S4I=L!#YE+9R!#YE&9Qf1!#7y5?S=M!xi&g!xi9N!xi&OQ=Np+01U!#On~!#On~!#OnHQ<vQ!#V<&9QQ=NO2S=P!ur~!ur>!{=&ZQ<U!s/$XQ9Y!{=~!{=~!{=,!#9JE!#6K,Q!{j$S=R!#b4S!#b1,RQ2bf0O2!#Nn$SQ!#b16f0!#50$p+01MO3S=T!sy$!#a_~!#a_~!#a_~!#a_WQ!$#r'2eO2!xN+UO7S=V!#aHS!#aE-1Rf0!+rP%S=WQ!#aE6!#F/%bQ=:O2S=X!xV/Y!t+$!~/~!~/6]Q<T!s/$[Q9\!xj~!xjq!};-=Q!wnP=SQ=6!w]5Q!|s~!|s~!|s~!|s%!{w-=U!w/QW!#\r$2e!#>%6Q!{S~!{S=aQ<S!s/$_Q9`!#=d~!#=d7=LQ!#@o'8!#@o8!,dR$S=[Q=Zp+01I!#@o~!#@o~!#@oXZO2S=\!ur~!ur>!y9&eQ<R!s/$cQ9d!y9~!y9D!$cL5!y9$]!y9&^Q=]p+01E!y9~!y9~!y9[]O2S=_!ur~!ur>!y9&iQ<Q!s/$gQ9h!#v@~!#v@@T!$hy6!y9$!-vL$S=aQ=`p+01A!$#Q~!$#Q~!$#Q~!$#Q^Q<qQ!$#G&Q<sQ2dO!#t#-b!#S1-b!#S1Jc!#Dx/Tf!+:T+Tf1!$V'2!#S8'd!#q9'=`O2S=e!xb~!xb>!|%&mQ<P!s/$kQ9l!#6<~!#6<Ck!|%9f!#6<%gQ=ff|!#69~!#69~!#69XfO2S=h!uo~!uo;!y3&qQ<O!s/$oQ9p!y3~!y3El!y39i!y3&jQ=ifx!y3~!y3~!y3[iO2S=k!uo~!uo;!y3&uQ<N!s/$sQ9t!y3~!y3Em!y39l!y3&mQ=lft!y3~!y3~!y3[lO2S=n!uo~!uo;!y3&yQ<M!s/$wQ9x!y3~!y3En!y39!$B{%=pQ=ofp!y3~!y3~!y3[oO2S=q!uo~!uo;!y3&}Q<L!s/${Q9|!y3~!y3E3!y39!%0C%=sQ=rfl!y3~!y3~!y3[rO2S=t!uo~!uo;!y3%:2Q<K!s/$0Q:1!#Nj~!#NjCo!y39!,uV$S=vQ=ufh!y3~!y3~!y3L=cQ!#Kw-uO2S=w!uo~!uo;!y3&4Q<JfR!s1$8Q<I!s/$6Q:7!#3K~!#3KCs!y>9x!#3K%yQ=xf`!#3K~!#3K~!#3KXxO2S=z!uo~!uo;!y>&=Q<H!s/$;Q:<!#3K~!#3KB!%>XB!y@${O3S=!,qP$S=}Q=|f\!yE~!yE~!yEL!#[CX!$u}E!$Ny+~!$NyK!#[a11V!#[a->0!#[TBQ1!%fi%f0!%UV$>1!#[G%wO2S>!#[J/f0Q=|p!&wr%B!{}~!{}9AQ<G!s/$?Q:@!{}~!{}BR!%F_0!{f$>3Q<|O2S>4Q>3fX!{f~!{f~!{fK!$C8BS!$[>3ZO3Q!$[#@!$ZX[;pQ!$Y/G!$[><!$A1-!$X9pf3!$'$$!$W]$!%D|%Q1;Q=If5O2Q!$W`Q=!%M;&>3O2S>5!$W>%>3fX!$?5&!$W;~!$W;<<BQ<F!}P$EQ<A!s/$CQ:D!zV~!zV>!s%bQ!#lHr!$Qc<!{7<!$bE=!t6:3!sZ<!$XQ88O6S>6!s[R9O6S>7!s[R:O6S>8!s[R;O6S>9!s[R<O6S>:!s[R=O6S>;!s[R>O6S><!s[R?O6S>=!s[R@O6S>>!s[RAO6S>?!s[RBO6S>@!s[RCO6S>A!s[RDO6S>B!s[REO6S>C!s[RFO6S>D!s[<!s=P!$}S<GO6S>E!%=q<HO6S>F!sF=IO6S>GO7!s$K!$CUT!#:=$B012Ai2P4__p4!s4$Pi2Q4__p5!s4$Qi2R4__p6!s4$Ri2S4__p!0xf$Si2T4__p8!s4$Ti2U4__p9!s4$Ui2V5__p1!%,w$Vi2W!s5$!%;5$Wi2X!s5$!%;6$Xi2Y!s5$!%;7$Yi2Z!s5$!t_%Zi2[!s5$!t`%[i2\!s5$!ta%\i2]!s5$!tb%]i2^!s5$!tc%^i2_!s5$!td%_i2`5__p2!td%`i2a!s5$!td%ai2b!s5$!td%bi2c!s5$!td%c!#9-U!s%5Q!#|J';f2!#>L%;f4!$oU%;f6Q1;f7Q1;f8Q1;f9Q1;f:Q1;f;Q1;f<Q1;f=Q1;f>Q1;f?Q1;f@Q1;fAQ1;fBQ1;fCQ1;fD!%6i%!%+-$EO2fFO2fGO2!s$K!$II7!#?Z$!s+$A!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cf!%av$!%96&<{Q!&?BN!+#eH2nO4S>!-0X%>I!&?HO!sa$J!&?KC!+#|J!u$5>!-0o=>J!%e=Z!+#|$>KO!&/B0>K!&%W&1!%e7=mO4S>LO2S>MQ1TQ>!/4t$S>N!yf,S>O!w{,=J!&RAM!'xI$>!%=t$C!uY%!$x3&>Q!ty$z!#N73RQ2!1@0%>5Q>4O2S>!%gJ&16Q=|O2Q=}O2S>TQ1;Q=zQ=yO2S>U!wZ'q!ww9!yI'=!-Z[CS>V!t$$wQ=vO2S>W!s4$tQ=sO2S>X!s4$qQ=pO2S>Y!s4$nQ=mO2S>Z!s4$kQ=jO2S>[!s4$hQ=gO2S>\!s4$eQ=aO2S>]!s4$_Q=^O2S>^!s4$\Q=[O2S>_!s4$XQ=;O2S>`!ur,<!+A_%<{!wk$O2S>a!sR$PQ=OO2S>b!xY,=JO2Q=KO2S>c!sJ$DQ=BO2S>d!s4$9Q<!vb$eQ1;Q<yQ<!uD$fQ>Rp+02PO!#JV$!#RM~!#RM~!#RMG!s%b!#Ju~!#Ju~!#Ju9!#JZ<!#J?<!#I|<!#Ia<!#IF<!#I'<!#Hh<!#HM<!#H2<!#Go<!#GT<!#G9<!#Fv<!#F[<!#F@j>EQ>0O7Q>FO7Q!#EGW!#b+D!s+$!#EG/!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!%nu$!27K$!#CI~!#CI|fE!$B#%wO2!#CPU>2!#CP~!#CP_>OQ>Q!#]U&RO2Q>SQ>TQ>UQ>VQ>WQ>XQ>YQ>ZQ>[Q>\Q>]Q>^Q>_Q>`Q>aQ>bQ>cQ>dQ>eQ!#9m~!#9m>O4Q<@!%U=+:k!%U0%:H!%Q,$>gO1S>h!%U0+m!%Qh%>gO2O3S>i!%U$B:k!s[$!%{i$mO2Q>hQ:eQ>gO!%U$J>!s%$!sh%!tE$!%U$%HO4S>jQ>i!#;|3!%U$-RO2S>kO1S>!%|9,>kO1O2S>m!%U$%<fO2S>n!%U$/<f!$|8&Q<gQ<f!%bu-f!%U$-<g!%U$+>o!%U$?`O4S>!%}'$O2S>qQ!#i6|!#i?;!%t,'OQ;RO1S>rO1S>sO2S>t!#iZ3!sS$>rO2S>u!#ie0S>v!t%3>u!sf'^Q;V!sP-w!sP&!s/+!t\5>s!wX%x!sr'tQ;_!%tv:Q!sM+!%tO'>tO3Q;Z!sX3!tI5>v!#ko+!s$1!%0B=;df6!%t#0!%=p,4O2f6!%0816!sB&6O2!%0?$!%0j36!sj05!sj%!t0'!%0qEg024YS>y!#;s8!%Yx?!%0p$!12%$!2;q&S>z!wG%{Q;u!%sc+2T!s<%|!%Fw&6!#nRY>6!sW;!u9]1AQ!u+'}Q;uQ!tt7=2O8!#pW^>!%tkF!%x|7Q=3!%K`G!%<i&!%3ra!uy&{!%3r2!#r[$!%3IRi2d4__x!#]W$di2e4__x!#]V$ei2f4__x!#]U$f!s+$!#s3:!s%+!%K{$f5O3g025=S>~!#U<'f!&@>&4f6O3Q!s@,Rf2Q!%L@+!#6{$<8!2KT$!1LZ%f!1^x-f5f!&Wx$!s4%7f8!s@+7!%ME'!'\9%f7O2!%5%9!s+5!#to6d!s+$e!s+$f!s+$!%Mc0>!#YP7?!$z7$S?1!#R0+>P!#R0$>P!'&>&2|Q1^Q>HQ>JQ?0Q>PfBfUp+01Np+024p+02Up+02kO>!x-$!#>j~!#>j,!&13$!#us%CQ<EQ:KQ!#<o8>lQ>mQ>nQ>oQ!#;+rQ!#:u2`!#|m;!%G[C!#4&Ww!$-T/!#5hD<4!#4,\!%NP/!$0;E!%WH,!~OP!%I3-!|@$1!|@%!}D'S?!%|m'Q1=f2!%|M%!}I&4!}'+3Q=7O!%|dF?f0Q?1Q?0!%xU+bO2fBfC!{O$O!u'%!{@~!{@5!{>$DQ:YQ:OQ1!&aP=!&K72:H!&K7BT!&K7$P!&K7$\O5O5S?3O4S?!&fw+!1Z]'!&aB1?!+F{%!#HQ&!&b[2?!2cK'!1hQ'!#ei@]!#ei,!%ye&pO2O3f0!ujNu!ujCV!uj%R!uj%^!uj%!2`U-!ug;!t93<e!t9C!,gT$2!,gT$2!,gT$?6O4S?7!vX@!1n;&S?8!#9K,!t_D>p!t_CX!t_%T!t_%`!t_%9!x6B!196&!x4Ia!x45!#9k5aO4S?:!xK'!uTH?:!uTCY!uT%U!uT%a!uT%;O4S?!+gf$g025ZS?=!t<6p!~F$4Q14Q:FpB0125f0!%Ip$2IO6Q<?Q!s^&!&fN$4p-0f0Q>~g0266S?>!s6%!s-'>~Q:~Q>~i2g1pn0112g00031000!#iG&Q>~Q>~!sB/12g!s'$!sB$!s?$5000300!sA,i2h1e!tm$hg026[S??Q2|f0O6!tY%77S?@!wnId!wnHdO4S?A!wn%O2i2i1!#5#$ii2j2H!&/l$j!t_$j!2V9$!yY9!//D&Q!tlKb!tlHbO4S?!+i3$+02!&SY$2!t\,n2!w4+211000!s'$!sF$ii2k2_H!s2$k!&Sz$n2!sF%00012!s/&i2l3Hol!sM$lQ8nQ:RQ:Xf6!s1$SQ:Wf2!s1$UQ:V!$O~~!$O~?>NQ>LfC!$O\~!$O\~!$O\Q>M!ud~!ud;!#RX$!s$Qi2m2Li!sf$!&kN,!&r_;ZO4S?CO1S?!0:f%?D!#sP%!sc1XQ!sL%EO2Q1RQ?!//W&8oO2S?F!sW1!&r6,!s\%G!s\&G!0^w,!&9W$!#tL'!%R}5!tj$!'hE%?H!te78!,Bm%8o!sD42b!sD&R!sD$!/bg/!t?$8!,:]%8z!sb4!&p~8!t]$!08O%?I!vD8!u::!,uE%?J!+Y2-!t8+k!s[9!+lb%?K!tm8l!s[9!,kg%?L!s[8m!s[9!+dX%?M!s[8n!s[9N!s[&N!s[83!s[9O!s[&O!v\8o!s[9!#Ow%?P!+\hF!sX$Q!#}r+?PQ!+FvE!u/,s!sx9!,rC%?R!u/7!$XPB!sh$SO3S?!'ea%?!+i[D!sV%!+i[%?UQ!|q1!sY+z!sY4!&\5%?!-wd'<@Q1RQ:BQ9!'w:;o!$0D5p!&@+$!$0&0!-tJ%?!+hE=9!'va@!'$n$?X!#<~H[O4S?Y!up%!tV'?!+hI=9!'ve[!wj$ZO3S?[!$/[1?[!$/[F!sf$!+b<%?\!y<&!s$Ue!#DP6!t&$]p+02AO6!xn1!#7z3!v~&^O1S?!+bI%?_!#7x:!sL$!0#W%?!,h>&8vO2S?a!sW1!#7x-!s\$b!s\&b!#7x,!v>+9!yx$TQ90!~{79!,9}%97!#7y7!&g<%8v!#7y69!0`r%99!#7y7!+H\%8y!#7yE!vH&!-t:%?c!#7wE!sY&!/{i%?d!#7uE!sY&!12`%?e!#7sE!sY&!,f8%?f!#7qE!sY&!+`&%?g!#7oE!sY&!1,/%?h!#7mE!sY&!&mc%?i!#7kE!sY&!-jr%?!-jrC!sV&k!#7g,j!#7g^!sv&!-j@%?l!z08!,OB%8t!#7<C8sO3S?!-j^%?mQ!|51!sY+z!sY4!+XU%?n!'fs39!/\KJQ:NO4S?oO!'f`9!sF&pO!'f^1!'<U'!$AC=!sb$!tf%!$AA<!t/&q!#8R%r!#8R<!tS$!#7,,!#8=F!t+&s!tT1?r!#8;<!t43!#8;H!y$&tO3S?!1&O2?u!#89B!sd&!#4R%?v!#87]91eQ8nQ92Q9@Q8nQ8w!{|,!#?8/!xa%!#XX&!2%@1?oO3S?w!2/|$?x!xi'!#=s,!/n|&S?!'4L$!2&]2?sO!2&L-?xO2S?z!sm&8w!$g_~!$g_@!&8M9!#y#%!s6E<h!#M$$!$q'_=E!#iU/!#i1Y=F!%yb1@!#h]I!#sP3>1Q1;Q=6f2O2f4!#gz9!#q2,!'ICG!#^22=!#^2Ce!#^2$a!#XQ$mO5O5O4S?{!zh?{!25:+=;Q=:fB!%m;$5!ul$!#SY~!#SY,i2n1E!vs$nQ?yQ!'JQ$!{w2YO!23EA:9!uA&p+01Xp!-eq$Q?z!#^b$k!%7j%3Q9?p+025!s4$4Q9>!2SW2!#3T%|!wm$!}g'?!+g4&S?}!x-,?q!'L+%!#^$7:N!#ik'S?~!#:'0!1Tt3Q?3O4O1S@0!#:f$@0!+3s?!sU$S@1O3S@2O!#;5&!#;/4!sH%!#k='g027VS@4Q@2Q!s<$?!'Sb%!#juO!#h%CU!zG%Q!zG%]O5O5S@!#ju+S@6!{j-!#ma2!sN$!vt=!#ke+2S@7!wR-7!s\$S@8Q?8!w3D9!w3%!#F7%@9!w3B9O4S@:O3S@;!w3?!sH$<!w3'Q@4Q@;Q!s7%5!tO6!w@+!u7%<!u7&=!up:!#i{3B!wNCZ!wN%V!wN%b!~o%!#md$@>Q?@!vEC!'XYE!->HD2!->H$2!->H$2!->H$@?!wG%!-_c%@@!wGA@?O4S@AO3S@B!wG?!sH$C!wG0BQ!s7%5!sx5!wG%p+02_!#gU,ni2o3_H!#gB$o!#g6'!#@u$1!#g6+!#gb$!#g\7!sL4Q94!#?>$5Q9=Q8nQ?|!2`BC@1!2`1%!si$!2gw7?w!2`R$@D!2`<M!#w3+!2`=<!#5T$?}Q?~!2b:RQ@!3X<$!u0/f0Q@6Q!}d%!}V&!s{R?;!s{8=Q!{-&!suR!|Y4A!{'C\!y?%X!{'%d!|Y%!wg3!y`3!yY80!yYH!sL5!uR$@DQ?=!#;A4GO!uj%3Q1}f0Q!2n[/2O3S@EO3i2p1g!sr$pf0Q2Bp+01]O6!vM&2B!s\11O3O3!t:&2B!t'$!2p?,!#u0$:~!#tg$i2q1i!uV$12p!#tU+41012q!t@$hQ??Q@E!#tK%!#4$$!zn+3O!$30+!2oJ&3!'k1$!z~95!#y{-!2oC+4O!'_v$!{:,!'F<$!#tQ$r2E!&}1$r!t`$ri2s2d!vz%s!#>Z%6Q9<Q8n!tX%g0283S@!#L~18!2QG$17Q8uO1S@Gg029PS@H!wT/NO3S@I!#H{%2?!#4X%@!#_04Z!ss'!#8P%T!#a%&!sv/!#6A$!$--&!&kT$Q@GQ?@Q@If!s8$]!z1,!uA&8Q9;p+01ag02;2Q8wQ9:!$J}%99O2O3!#n`2Q8nQ8qQ8~g02;LQ1eQ2rQ8!,~P$S@Jg02;hS@KQ1!%/H%!wB%Q2r!zv%Q@KO3!'TE+2!yV$1S@L!#Lh1!'Kd$!#c[%!se$2f1!se&!sQ%S@MQ@L!sF,3f2!sF0g02<H!tC%f0!|c00!|=-!$=O$7!t}&@MpB1!s;$1127f0Q9^Q16!#:3&!y7$!$lZ%eQ@KQ@J!{a&!s4$1e!we&@!$h+%f0Q@!s4,Q2rQ:H!#X]%=Q1@!2PL+S@Np,3HB0O2S@OQ@4g02<iS@P!{3/3!#V9$@Ng02>FS@Q!xh-!{s%!#DI$2O2!#Sq/1g02?cS@RQ?!|;&=p,2DW!#Js0:GO3S@SO2S@TO2Q@S!sj-100!s[,!uA'!#l+5\!|}%2Q!#l}8\O4!#[C12S@UO2!vN>!$qJ5!t3+!vG$Q!vB/!sE%!vD&Q!v?6p!'WT+!#W41@R!sB%!yy$!uw4!sH$UO2O3i2t1!$\m$t!|4&@4Q::!v=5:3!v%+9~!um3O2O2Q2r!yt%O2f0!$80%i!yW2!|i$y!ue&!s=2v!u|;Q8p!uz?!#4H%!y;3Q@RQ8p!y608t!tv$8t!xyC?!0\q+?j!ub5!u-,@J!xOFZO4S@V!xR?Z!xRCZ!xR>Z!uZ0?T!tp$?T!sR2!uZ5Q!uZ,P!x>63eQ8qeQ8nQ8rQ8}!#QQ%10g02AKS@W!u]9XQ@!,X=&!#8#$]Q?]O3S@Y!s:-HQ?HO3S@!'n6$3g02Bh!#^a,O2S@[Q?ZQ?ZO3S@\!s`,8oQ8oO3S@]!s:-zQ8zO3S@^!t0-MQ?MO3S@_!s:-NQ?NO3S@`!s:-PQ?PO3S@a!s:-QQ?QO3S@b!s:-GQ?GO3S@c!#:Q+@!+Tx&S@d!s9&9I!xm7[O4S@eO3S@f!#86&gO2S@hO2S@iO2S@jO2S@kO2S@lO2S@mO2S@nO2S@oO2S@pO!'Cb$0Q@X!'6|$@YQ@p!}d&?]!s:&ZQ@o!s:'H!s:&\Q@nQ:dQ!vm$!s:&]Q@!$`?&8o!s:&^Q@l!s:'zO2S@q!s=$_Q@k!sy'M!sQ&`Q@j!s:'N!s:&aQ@i!s:'P!s:&bQ@h!s:'Q!s:&cQ@!$`x&?GO2Q@dQ?@Q@ff!$<D%!#=a,!s$7!wV'0Q!z<2!~`$!z7290!z7$!s7-7!z4$!s7&@[Q?t!yw$!sH-9!yt$Q1;Q8{!xk-g!yc$!s7-h!y`$!s7-j!y]$!s7-k!yZ$!s7-b!yW$Q!yA+?pQ@e!#C7-!s$5eQ8r!}6%uQ8|p+01\Q8u!s8%xQ8{Q:hQ:a!$dL4lQ:nQ:rQ:tQ:wQ!$N[s!&J#_!$NP9=~O6!&J@R?!$mO5f0Q<:Q<9p+01L!$7p~!$7p58xeQ@q!zl,i2u3Ha!#K=$ui2v3O2!$YX$v!#S_Bi2w3O2!$Z;$w!sSEx3O!%7j%x!#T;Bi2y3O!%8N%y!sSEz3O!%92%z!sS'1!sS<{3O!%9n%{!t$E|3O!%:R%|!sSE}3O!%;6%}!sSE~3O!%;r%~!sSD303O!%<V$30!sSE13O!%=:$31!sSE23O!%=v$32!sSE33O!%>Z$33!sSE43O!%?>$34!sSE53O!%?z$35!sSE63O!%@^$36!sSE72O!x/$37!sRE82O!x-$38!sRE92O!x,$39!sRE:2O!x+%:!sRE;2O!x'%;!sRE<2O!x&%<!sRE=2!#XT$3=!sRE>2!#;#$3>!sRE?2O!x#%?!sR=i3@4Hok'pB213!%$J$ki3A2Eo!s`$A!s`+!#3B3i3B1a!s]$Bi3C3Ez!xf%Ci3D3Ha!s3%D!se=!s`'E3Hsw!sS$Ei3F3Hfd!s3$F!s`?!uU%G3Hsr!sS$G!sSEH3Hz!vW%Hi3I3Hz!v8%I!s`C!t$EJ4Hout!st$J!sTEK4Hmsg!sT$K!sTEL3Hf!uY%L!x]EM3Hok!sS$M!sSEN2Hm!sR$N!sR?212ifD!#NI$!s^%O3Hil!s_$Oi3P3Hib!s3$P!vfc!s+$0!sL7127!sL11!sLCi3Q2H!y]%Qi3R2Hs!s2$Ri3S2H!z&%!%0V$!#;9$po").
Qed.

Lemma mspec_bind_mret : forall {A B} (P : assn GSt) (x : A) (f : A -> M GSt B) (Q : B -> assn GSt),
  mspec P (f x) Q -> mspec P (mbind (mret x) f) Q.
Proof. intros A B P x f Q H s mo HP. exact (H s mo HP). Qed.

Lemma comp_keep_trans : forall g1 g2 g3, comp_keep g1 g2 -> comp_keep g2 g3 -> comp_keep g1 g3.
Proof.
  intros g1 g2 g3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12)
         (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  repeat split; try congruence. intros E. rewrite B12, A12; [reflexivity | exact E | rewrite A12; exact E].
Qed.

Lemma comp_keep_dl : forall g1 g2, dl_keep g1 g2 -> comp_keep g1 g2.
Proof.
  intros g1 g2 (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
                & K20 & K21 & K22 & K23).
  repeat split; auto.
Qed.

(** The direct write-out done: nothing pending, only a pending seek's zeros left to write. *)
Lemma wc_direct_done : forall (g : G), wc_ok g -> g_direct g <> 0 ->
  wc_ok (in_advance (s_ain (g_strm g)) g) /\ obound (in_advance (s_ain (g_strm g)) g) = DW * skp g
  /\ comp_keep g (in_advance (s_ain (g_strm g)) g)
  /\ hblk (Some (in_advance (s_ain (g_strm g)) g)) = hblk (Some g).
Proof.
  intros g (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw) Hd.
  assert (Ea : s_ain (g_strm (in_advance (s_ain (g_strm g)) g)) = 0) by (cbn; lia).
  assert (Ha0 : 0 <= s_ain (g_strm g))
    by (destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H19 & _); lia).
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *;
            destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                             & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag);
            cbn; repeat split; try assumption; lia|].
    split; [split; [intros E; split; [exact Ea | exact (proj2 (proj1 Hfr E))] | exact (proj2 Hfr)]|].
    split; [exact Hmsg|]. split; [exact Hout|].
    split; [split; [exact Hz1 | exact Hz2]|].
    split; [split; [apply in_off_advance; [exact (proj1 Hsr) | lia] | intros E; exfalso; exact (E Ea)]|].
    split; [exact Hfd | exact Hsw].
  - split; [unfold obound; rewrite Ea; replace (g_direct _ =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hd);
            reflexivity|].
    split; [unfold comp_keep; repeat split; auto|].
    apply hblk_same. repeat split.
Qed.

Lemma wc_ok_again : forall (g : G) v, wc_ok g -> (v = g_again g \/ v = 0) -> wc_ok (set_again v g).
Proof.
  ltac2:(KReplay.run1z (kr_t_MWCompTop ()) [] "#5C$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3g0000S10g001MS11p,2DSp,2ISO3g004mS12g002jS13f1O1g00;YS14g004SS15Q!sE$O\S16Q!sd/f2O4S17g00Q9S18O3Q!sZ$RXS19!sO4!sB%T9S1:!sk6;!sE%U]S1<!sa:W?S1=!sB:XaS1>f2O1!s5%ZJS1?!sN03Q14Q15g00[lS1@g00\LS1Ag00]nS1B!s}4!u{$_IS1C!vA$_iS1DQ!v$'5KS1E!u;6Fg006hS1GO3!sR%Q!s9$>5S1H!t053O2!s$1Q!t1'f2g01Q_S1I!s\13O4!t$'f2Q1GO3O2Q13g02CHS1J!sS2f4O5O1pB1000f0!t_'!x024O4Q!x$&Q!w{35!v|$Q!wv3!s='<!s=9=!s=9>f5!wd$Q!w_05!w_'Q1@Q1AQ!wP35O4O1Q1CO3!v;+Q!wA35O4S1KQ!w</KQ!w735!w79!uk56!uk96!uk96!uk9!s='>f6!uk66O3S1L!un@6!unF6O4S1M!un0M!un46!un5!y},6Q!yx37!yx-6!yx,Q!ys37f8!ys1!vd28!vd99!vd99!vd9!s='>f9!vd69!yQB9!vaF9O4S1N!va0N!va49!va7!uR5:!uR9:!uR9!s='>f:!uR6:!uRB:!uRF:O4S1O!uR0O!uR4:!uR3!y3,:!y34;!y3-:!y3>;f<!y31!vH2<!vH9=!vH9!s='>f=!vH6=!vHB=!vHF=O4S1P!vH0P!vH4=!vH5!u95>!u99!s='>f>!u96>!u9B>!u9F>O4S1Q!u90Q!u94>!u91!xY,>!xY4?!xY->!xY>?f@!xY1!v/2@!v/9A!v/+A!v/6A!v/BA!v/FAO4S1R!v/0R!v/4A!v/3!tx5B!tx+B!tx6B!txBB!txFBO4S1S!tx0S!tx4B!tx/!x#,B!x#4C!x#-B!x#>CfD!x#1!un2D!un+E!un6E!unBE!unFEO4S1T!un0T!un4E!un1!t_$F!t_6F!t_BF!t_FFO4S1U!t_0U!t_4F!t_,!wM,F!wM4G!wM-F!wM>GfH!wM1>fH!uU6I!uUBI!uUFIO4S1V!uU0V!uU4I!uU/!tS2J!tSBJ!tSFJO4S1W!tS0W!tS4J!tS'!w$,J!w$4K!w$-J!w$>KfL!w$1!uI/L!uIBM!uIFMO4S1X!uI0X!uI4M!uI,!t=>N!t=FNO4S1Y!t=0Y!t=4N!t=%!v^,N!v^4O!v^-!#A8$S1Z!va9OfP!#Jh3!u68P!u6FQO4S1[!u60[!u64Q!u63Q!u64R!u6-!#;?$S1\!sY/R!sY4S!sY-!#8i$S1]!#F92!ut4SfTO5S1^O4S1_!#M^&fS!t+4TO4O3g00O>S1`!uN$!sG2UO4S1a!s@$!tAB0fVO5O4i201vpB0120S1bQ10!s\2!v\%!#O710O!#O7$S1c!z&$4g00LgS1dQ1Gg00mcS1eg00o@S1f!s`11O4S1gO1S1hO2g00MCS1iQ1hg010ZS1jg00?RS1kg00@0S1lg00@US1mO1O1S1nQ1kg0117S1oQ!s%,!sD&p!s,%qO1S1rO2S1s!{s+4Q!tj&11\S1tQ!tQ%uO2!s>$ug00=XS1vQ1n!yb4!u$$wO2S1x!su0g0139S1yg013VS1zO1g0159S1{!t+&|!t+&|Q1z!s`&g016US1}!vo4!t3$~!#7;%}!{Z41!{Z%!u?,Q1wO2Q1iQ1wQ!u]4kQ1l!s%'!v9$O1S20O1S21!{k41O4S2!se$dQ22!sb1!s%5oQ!v|$23!s|%!s$1S24!tW+}g007_S25!u>;}g0187S26!u_Bg019SS27!u+68!ux%28Q1j!x#$kQ23O1S29O2S2:!tZ/1;1S2;!tZ?<MS2<!sG?=jS2=!sG??HS2>!sG>0f6S2?!ueE@iS2@!ue6A!ue&AQ!uR-5Q12g01BFS2!yI5Q1@!sE%CcS2CQ2AQ1GO2!yT$k!y0$n010!s#$20000!#:E%}g01D@S2D!tyD0IMS2E!sJ,g00JiS2F!u36GO3S2H!u8&H!ww,!yn%20!yV%IO1S2JO2S2K!}p6E\S2L!t#,Q!s{%M!zz&MQ!}V1!s^,G9S2N!s^4O!t[&OQ!t;%g007FS2P!#5H&~g01HVS2QO3O1!t0$!sj0!u[22!#8D$!#3G$FO2O2!#:g$!t^%!s|,w!#?'$1!x$+J4S2R!s1%KOS2SQ11g01LlS2T!t05!uU$v!xE%Q2CQ17Q2QO2S2U!x@'Q1n!xC1!t\%3!t\%!#40$NGS2V!yC6!tp$!t[$Q!tV&0kJS2W!tVCU!x:'!yh4!tK50LFS2X!v%$!wp%iQ1Gf!vE$if0!#4,/2I!#3a'2O2i211cpB0121S2Yg01OeS2Z!tt%;9S2[Q12O1g01PBS2\!zy53S2]!{G&i!u[']O2Q2JO2Q1}!#<63!{U$O2!s$SS2^Q1;!#QX33O4S2_!#Ln34O4S2`!#c='L!#A'<7!#A''S2a!#A-<8O4S2b!#A--2b!#8A38!#A-$S2c!|7/Q1eQ!#=C1!#>q2!vC49O4f9O5S2dO4S2eO1S2f!|e&f!#:54GQ1tQ!sL%g!}k&gQ!#<b7Q!sw%hO2S2i!sl2yQ1zO1Q1{!sq&j!sq&j!#<T+Q!#<O4!sx&k!#<P:!sF$!#<Q12h!uB&h!uB4!#<74!t/&l!t\&lQ!#;S-Q!#;N1!t</}Q26!tYE7!t;7m!tn&m!#8`-}Q!#;/1!t;2<!sC?=!sC?>!sC??!u:E@!u:7n!u:&n!#:t2Q2!wh6!#5Q+2n!#:kHQ!#:f1!th8!#:b,!#8$2!tu&oO3S2p!tz&pQ!#:>4Q!#:90!sV$q!x{&qQ!{+1!sY+N!sY4r!t1&r!t1'!#91'2kQ!#:&H!}lD:O4f:O5S2s!#:S-!}83sO4S2tO!#:h:2h!#:h/!#9--Q!#:Y1!sr$O!#:Z36!sK5!#:l%u!#:l<!t`$!#9G+Q!#:g1!y;&!t`5W!t`Du!#:d<!tC4X!sX$YQ2Z!t'$!#9r$Q!#9m1!z$%3S2v!#9n2v!#9n<!z]&O2!s$Si223HswpB1122i233Hfd!s3$3i243Hsr!s3$4i252Hz!s2$5i264Hout!s4$6i274Hmsg!s4$7i283Hf!s[%8i293Hok!s3$9i2:2Hm!s2$:fUQ11g02DhS2wQ12Q12g02Bh!v4-O2S2x!sA+FDS2yQ11O1Q!s-'!#>I%!s%Bg00iLS2zQ2xO1S2{g02Gb!vU,O2S2|!#Qb8g02IAS2}!{j1GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OK!#RO&2~!}y0!#;{5!t93H!t;QOKS30O4S31O1S3!zb$iQ32!#<=9!sL%3!#3o$3!~';!sw%4O2S35O!#<=:!sq%6!sq&6!#<=@!sx%7!#<=;30!#6d334!uB&4!#<=F!t/%8!t\&8!#<=@!t<-!#<=4!tY6!#<=2!t;%9!tn&9!#<=@!t;1<!sC?=!sC?>!sC??!u:E@!u:7:!u:&:!#<=C30!#<=-3:!#<=Y!th7!#<=>!tu%;O3S3<!tz&<!#<=C!sV%=!x{&=Q!{+1!#<=7!sY%>!t1&>!#<=337!#<=J!~-3I!~0QOKS3?!#<W=3?O4S3@O!#<W:34!#<WL!t7$!#<WB3?!#<W&3A!#<W<!t`$!#<W=!yU%!#<WC!t`53A!#<W<!tC4!#<WH!zB$3S3B!#<W13B!#<W=!zw%O2!s$SS3C!$#R2!x2&D!#O]2!yQ4J!ySQOKO4S3E!#PE2!s}4K!t#Q!s}%FQ1>!sp4L!srQOKO1S3G!#oU/!sz4M!s|QOKO3S3H!#Ri;!t-4N!t0QOK!#4_$CO3S3I!#SQ;!t54O!t7QOKS3JO4S3!$8B/3!$8B3Q3!#t7%S3Lg02J^S3M!#4~$p,2FKO2S3NQ1d!s3$!|D$o!#fU+S3OO1O2S3P!#5^/1ef!s>$Q1i!s2&!#<_%S3Q!sO1t!sO'd!s2&!#4R$f!tE$R!sY%S!sY-!#>k'!s^-!s2$!#>k%S3T!sT1sO1S3UfN!t[$fN!tV$S3VO2S3W!sP,3UfM!sH%M!sH&XO2S3Y!t{/!tb%ZQ1ifK!sK&[O2S3\!sK,21f!~J$dfJ!#>m%S3]!t40G!t4%G!v-+^!sE0E!sE%E!sE+_!tP0C!sE%C!#<I%S3`!sd0B!sE%B!sd+a!sE0!#f=$fA!sE+b!sE0@!sE%@!sE+c!sE0?!sE%?!sE+d!sE0!#;-$f>!sE+e!u00=!sE%=!u0+f!sB$5Q12f<!#8x'f=!#>BBS3g!tE0;!s~%;!tE+h!tE/!#>G/f9O3S3i!sW$Q3i!#<~%S3j!sX1L!sX3k!y}%3kQ!zO'l!sX'!s[+N!s[3!#Xg%3m!#>52fN!#>49!$:k$!{c$LO!#<y,S3nQ!#<|,fK!#<{;fJO!#<h1fO!#<U%o!#<U;!t;$!#;7%S3pQ!#<W5!#w]2D!#4H3P!#4JPOKS3qO5!#=U6fI!u:13o!#=B;!u0%S3r!u3'sQ!#=G;fLO3S3tO3S3u!w}$!#=7't!#=7%S3v!yl,D!yl%D!yl+wO2!s$SQ3NQ3PQ3M!y=,1efQ!#5m,Q!#5m,x!yf01t!sO'd!s2&!y0&MO2S3y!sY%z!sY-!#5m+!s^,!s2$!#5m'{Q!|E/P!uW%P!tN+|!sE0!#nX$fO!#5=%}O2S3!#Q+/!tW$40Q3XO2S4!#HK,21fL!tN$fL!#5X&42!t&0I!t&%I!tI'43Q14Q!#5^-1G!#5^+!#35%4!sB$3w!sp0!#5d'!sp'5!sK$a!s+$b!s+$!#h-/!#4q+!s|'6!sB$!|e$>!|C,?!#43C47!tW0!#53'!tW'8!tE/!#430;O3S4!#ON%49!#43&4:!sX1L!sX3;!xC%4;Q!xm&4<!sX'!#437!s[$!tf%Q4=!#433P!#43:<O3S4>!z+&NO2S4?!#49,4@Q!#49-M!#49<L!ts%A!#4</Q!#4<$4B!#4<<N!#4<,4CQ!#_F6!#4&1RfQ!#4-NOKS4D!#4$7!#Oh%!t~'4B!#4$<!tt$S4E!#JFBfNO3S4FO3S4G!wo$!#3}&4F!#3}&4H!y^,F!y^%F!y^+I!s,%JO2!s$MS4KQ14Q!#3X$!#3'$!~[%!~B%!}~%!}i%!}P%!}7/!|v/!|];!|D%!{i%!{P%!z|%!zP%!y9%!x%9!#9?2FQ4DO5O4Q!vh+!uaQO2Q!#674R!#67,RO1Q4?O!#U00!#6&+!sQ,!s2$!#\^-!wY'Q!wY%Q!#5`$4LO2S4MQ!vl+!tG'!|9%NQ3V!sf/21!#E+$dfM!#\+-!t&'J!t&%J!x]+O!sE0!$$:$fH!sE+!#H2/!yC,!#Y]+!#D\$!x+;!s`+!#Co'!#Z?1f?!}a,@!#Z'F!#Cj0!#5>0<O3S4!v\%Q4Q!#YVB!sU%R!wT%4R!w{2!sX'4!#YC%4!#YC3!#3a$!#5#6=O3S4S!#5#%OO2S4T!#X54Z!#4r7M!w=%U!#4r/R!#4r%V!#4r<O!#m7A!#4o1!#4qQ!#g/$!t{$!#6]-4V!#4]<O!#WzFfOO3S4W!#Wg14W!#Wg&3^O2!s$QS4XQ!#PY&Q1efSO1O2S4Y!#A5%S!#A5%S4Z!xT&4YQ4ZO2S4[!xe01t!sa%!s5$!s2$Q4T!t/%!#N:,!~6-!sT,!s2$!#A:&4!#NI0!z+$ifR!tS&^O2S4!|O$!~?%!tM'!yK%`Q3}O2S4!#Mh,21!#Pd$dfN!#@y'!#Mh0KO2Q3[O2S4!#67$3!s~0!#Oq'!#?t&d!sK$IQ!~$>!sc+!#O2'!sc'!}A%!{r$@!zl,!$6-CS4f!t+$!#O3,!~$3!|P$g!}0&g!#@@'!#N#1L!sX3i!~'&i!ws+!#N#'!~-+S!s|&S!~-4R!~-;>!#M<'PO!#M<-4kQ!#@%-O!#@%<NO!#M<2S!~2&l!~2=P!#?~-mQ!#:{EH!~G4T!~IQOKS4n!#M<,!#47-4l!~L=!ty$S4o!~ODPO3S4pO3S4q!wZ$!~R+p!#@''rQ4PO2!s$SQ!~B+T!~B+s!#Lx0tfU!~1-UO!#LO&!wN$tO!yF$u!yC-!~;,!s^,!s2$!~;+v!sT,3UfT!|-%T!#<''!#JY0!z7%fS!tk&xO2S4y!zZ/!tW%zQ!#>0$!#MS,21!#MS$dfP!~T+!#B7$YQ14Q4!#K80!#L['!}]'}!sK$PQ!#BP+!~N4!#Zs%!{,$B!zc,C!~%E~Q!#>'3!~%1?O3S5!$:I$Q50!~%'5!#pK1L!sX3!|>$dQ52Q!wa&5!#4x'!s[+N!s[3!#vj%54!~:4T!~:;@O3S55!xx&RO2S56!~@-57Q!~@&\!~68!zg$S58!~90U!~9%59!~9=R!~9-5:Q!#=HEVfU!~'OOKS5;!#K97OO!#49/59!~4=!tt$S5<!~4DRO3S5=O3S5>!we$!~4'5=!~4'5?Q4!tH$S5@O2!s$KS5A!x`01e!}A'i!s2&!|z'5BQ14Q!}u%!}M%!}4%!|p%!|[%!|B5!|%M!{N/!zz%!zN%!y7%!x19!#7D2JQ5;O5O4Q!vp+!v&OO2O2Q!#4N9V!#4N,VO!#Js7U!~t%U!#4+$5CO2S5DQ!vF+!w%'!{i%EQ4^O!#Js0Q!#4/$Q!#Js,!#iC1L!t0%L!wY+F!t#0!#K@'!#Ix+!#@'$!wE;!s`+!#^X'!#JZ2C!}&,D!#JZG!#@^/!#4U0!~f$!#AU$Q5G!#JZC!sU$H!w;%5HQ56O!#JZ555!sv&5!#4>3U!#4>:AO3S5I!#4>%SO2S5J!#JZ4]!#4;7Q!w=%K!#4;/V!#4;%L!#4;<S!#JZPW!#4:P!#JZ,!#5~-5L!#3~<S!#JZGSO3S5M!#JZ15M!#JZ&4cO2!s$OS5N!#JX,tfWO1O2S5O!s8$!s5$Q5JO2S5!#s}3W!#4A,W!#4A,!#s}&5OQ5PO2S5R!s`-!}s,W!}s-W!#?C+5!#t1,3UfV!{k%V!}v&TO2S5U!t+$D!t^/!yI%VQ4xO2S5!}W-21!#KC$dfR!#?&&5XQ1!#Z;&!#s}'!#ss&!#>{%5!#6+$OQ!}e>!#Z_$!{>%D!z8,E!#>{C5Z!se$5!u7/!}L1!{t$[!|T&[!#>{'\!sX1L!sX3]!}O&]!wy$O2S5!#fi'!}R+!#A]$Q5I!}R4V!}R;B!#I~'!wE$_!#>g-`Q!#J%-!$y&$S5a!}_8RO!#J+2W!}\&b!}\=T!#>q-cQ!#9fEL!}q4X!}sQOKS5d!#J+,!#3a-5b!}v=!ty$S5e!}yDTO3S5fO3S5!#v`$!}|+f!#>v'hQ5FO2!s$SQ!}n+XO1Q5_O2S5i!#J+,!}4,Y!}4-Y!}4-!#wH,3UfX!}4%X!~:+k!sE0W!sE%W!}S&lO2S5m!z,/fUO2S5nQ!#<f$o!sA,21!#JU$dfT!}M+pQ1!#Ug&!#oh'40Q1ifM!}M+qQ14Q!#<P$!#@Y%!}Y4!#U2$!zN%F!z%,G!}MErQ!#<s3!}M1CO3S5s!|O&s!}M+t!sX1L!sX3!$mO%5u!|T&!v3$v!sb%!#?l'!se+N!se3x!t?&x!}h4X!}h;DO3S5y!t=&VO2S5z!}k/{Q!}k/U!#Tn<!#VL$5|!}k0Y!}k&}!}k=V!}k/!x:$!#<LBZfY!}]OOKS6!$9J7fSO!#I^0}!}f=!tt$S61!}fDVO3S6!sR$!#<d062!}f'64Q3W!vK$65O2!s$IS66!xh01e!}L'i!s2&!},'67!sO1t!}u-!s2$Q!ye&68Q14Q!}{%!}b%!}F%!}1%!|p5!|^M!|'/!{W%!zy%!yb%!xR9!#7?2NQ60O5O4Q!w9+!vKM!s$%Q!#4N1Y!#4/$Y!#4/$69O2S6:Q!us+!vP'!{i$6;Q5TO!#IT0U!#42$U!#IT,!#bv$!#n1'4NQ1ifN!#lh-YQ!vR>!tA+!#mi'!#I42G!|X,H!#I4F!#?S$1!#4?7DO3S6!$G@%6!$G@C!sU%!$G?%6=Q5!#ME/!sX'5y!#3v%y!#3v3Y!#3v:EO3S6!#zi&WO2S6?!$Ew8fV!#3s<UO!{%$@!#3s/Z!#3s$6!$ES<fW!#I>P[!#3rP!#I>-!#5^,6!$Eo<!t_4!#3[8WO3S6!$E[26!$E['3~O2!s$MS6C!#I<&!#=z+[O1O2S6D!s=$!s5$Q1zO2S6E!x_01e!sP%!#3~%[!#3~,!#R%/Q1t!sO'd!s2&Q6?!sO%!#|a$4Q6DQ6EO2S6H!s`,3UfZ!{s%Z!}^&IO2S6J!sV$!$&k/!yQ%KQ5lO2S6L!sA,21!#J#$dfV!#>m&6MQ1!#X6'!#m\&4`Q1ifO!#>m&6NQ!#T^'!}m<}!sb$!z[$H!z6,I!#>mC6!se$!$/s0!}T1!{|$!$1u$Q6P!#>m&6!$B50!}W0!sX$!#wA%6R!v|+!#M%'!s['6!#wD%6!#wD4Z!}Z;F!#I<'XO!#l<-6TQ!}W/W!}W=VO!#I62[!}T&!$yH<!t;$!#>I&6VQ!#8uEP!}i4\!}kQOKS6W!#I6,!#3Y-6!$yv<!ty%S6X!}qDXO3S6YO3S6!#vM$!}t+Y!#>N'[Q3|O2!s$SQ!}c+\!}c+\!#I6+3Uf\!|X%\!}Y+!#vg0!#PB$f[!|w&^O2S6!#\D0YO2S6`Q!#;r$!#va0X!|q%X!|q+!#a,$!#^m$!#ky&4zQ1ifQ!|q+!|Y$!$-n-!|}5!#SS$!yu%J!yS,K!|qE!#wM$!#<G/!|q1GO3S6e!{s&e!|q+f!sX1L!sX3!$yH%6!$yH%!v3%h!sb%i!sb'!se+N!se3j!t?&j!}44\!}4;HO3S6k!t=&ZO2S6l!}:/!#u=$!#<V+!}:<!}r$S6n!}=0]!}=&!$Di=Z!}=/!$Di7!}'3^f]!}/OOKS6q!#H`7WO!#3=/6!$DU=!tt$S6r!}8DZO3S6sO3S6!#N;$!}8+s!}8+uQ4_!vK%vO!}1FO2S6!#g9/Q1ef]!#;^,]!#;^,!$4x3]!#;^,]O1Q!yc'!#u?-!#=/+!sT,!s2$!#T'&6zQ14Q!~0%!}l%!}W%!}>5!}+M!|Q/!{}%!{G%!z0%6!$JcGRQ6!$Iy$!w_+!vqK!s$'!uK'!#4[,1G!{m%{Q6IO!#Hd0Y!#46$Y!#Hd,!#a&$!#kz'5EQ1ifR!#jr-!$88,!v05!tA+!#ks'!#Hd2K!|\,L!#HdG!$8O,!#4C2!~J$|!#3&%|!#HdC!sU$}!#4@%}Q6lO!#Hd56k!sv&k!#3z3]!#3z:IO3S6~!#3z%[O2S70!#Hd9Z!#3w<YO2O2S71!#3w/^!#3w$72!#3w<[!#HdP_!#3vP!#Hd,!#5b-72!#3b<[!#HdG[O3S73!#Hd173!#j|'yO2!s$KS74!#Hb%3Uf^O2S75Q1if^!#=2$7!#US3_!#3s,_!#3s+7!#US3_!#3s,_O1Q70!sO%!$L9-!#3s+!sT,!s2$!#3s&79!sT&75Q76O2S7!#HY,3Uf]!|8%]!t|&;O2S7<!tX/!yh%=Q6!uQ$>!sA,21!#If$dfZ!#?0&7?Q1!#W2'!#l#&5VQ1ifS!#?0&7!$Ed$!$7},!~+5!#WV$!zr%L!zM,M!#?0C7AQ1!$+`2!}k1IO3S7!$_|$Q7B!#?0&7C!sX1L!sX3D!vz%7D!wL+!#Ms'!}q+~!}q&~!}q4^!}q;J!#H{'\O!#H{-7FQ!}n/[!}n=ZO!#H{2_!}k&G!}k=\!#>d,7HQ!#8jET!~$4`!~&QOKS7I!#H{,!#3p-7G!~,=!ty$S7J!~0D\O3S7KO3S7!#P_$!~3+K!#>i&7MQ4!$[|V!~-%_!|0&N!#Hv/_O2Q7NO2S7!#8w/f]O2S7PQ!|^%!#Op,21!#IQ$df\!|C+RQ!#S$'!#ju'5nQ1ifU!|C+SQ1!$'z1!|O4!#Rd$!yG%N!x},O!|CETQ!#<03!|C1!vu$!$&A$Q7U!|C+VQ!|C<!sX$W!|C&W!{J&!v3$!#FX$7!t<+!se+N!se3!#VL$Q7Z!|^4`!|^;LO3S7[!t=&^O2S7\!|d/]Q!|d/]!|d=!}D$S7^!|g0a!|g&_!|g=^!|g/!#v2$!#;WAbfa!|YOOKS7a!#HM7[O!~g07_!|b=!tt$S7b!|bD^O3S7cO3S7!#p{$!|b+c!|b+eQ5!#`_$7fO!|[FS7g!xd01efa!#;V,a!#;V,!$FL01t!sO'd!s2&Q!ya'i!sO-!#;V+!sT,!s2$!#;V'!#h$0`!#;E$`!tD+kQ14Q!~'%!}n%!}U5!}CM!|h/!|<%!{^%!zG%!y79!#6x2VQ7aO5O4Q!wv+!w0I!s$,Q!#4J1!{~$lQ76O!#H^0!$#=$f]!#H^,!#`L$!#k+'6;Q1ifV!#G|,!$5{-!v&5!tA+!$iS'!#H^2O!|m,P!#H^F!$6S-!#4T2!~[$!$rD%7m!#H^C!sU$n!#4Q%nQ7\O!#H^57!$&|%7[!#433a!#43:MO3S7o!#43%_O2S7p!#H^9^!#40<]O!zM$q!#40/b!#40%r!#40<_!#H^Pc!#4/P!#H^,!#5s-7r!#3s<_!#H^G_O3S7s!#H^2!#U<&Q5mO2!s$IS7t!#H\+aO2S7uQ1ifa!#=T%v!xL01efc!#4+,c!#4+,!#Uz1t!sO'd!s2&Q7p!sO%!#Uz-!#4++!sT,!s2$!#4+'!#V#,3Ufb!{}%b!tk&zO2S7!$LG&7uQ7vO2S7!$c\0!yf$}!#?Z%!$r_,21f^!}v%^!#??&8!w7$!#V`%!#Il&6KQ1ifW!#??&8!$C3$!$6%,!~&5!#W+$!zp%P!zK,Q!#??C8!{T$!$tU0!}i1MO3S83!wG%83!#??&8!}:1!}l0!sX$5!vz%85!wL'8!#M|'!}o+o!}o&o!}o4b!}o;N!#H\'`O!#H\-8!$LU'!sf$_!}l=^O!#H\2c!}i%88!}i=`!#>s,89Q!#8bEX!}~4d!~$QOKS8:!#H\-!#3n,88!~'=!ty$S8;!~-D`O3S8<O3S8=!wZ$!~1'8<!#>x&8>Q5kO2!s$S!{~$z!$W`-!~D$8?!|<%8@Q!{y/`!{y%`!{y+AQ14Q!#R?$!#jO'6`Q1ifY!{y+BQ1!$&51!|,4!#Q{$!x}%R!x[,S!{yECQ!#;d3!{y1OO3S8!$IJ$Q8D!{y+!#wr0!{y0!sX$F!{y&F!{$&!v3$G!sb%!#wK'!se+N!se3!$>,%8!$>,4d!|<;PO3S8J!t=&bO2S8K!|B/LQ!|B/a!|B=!|z$S8M!|E0e!|E&N!|E=b!|E/OQ!#;3Effe!|7OOKS8P!#H:7_O!~E08N!|@=!tt$S8Q!|@DbO3S8RO3S8!#xU$!|@+R!|@+TQ6!$C6$8UO!|7DS8!#N]01efe!#;2,e!#;2+8!#B201t!sO'd!s2&Q!y_'X!sO-!#;2+!sT,!s2$!#;2&8!#P_,3Ufd!#;2$d!#;2$8ZO2S8[!sH0c!sH%c!sH&\O2S8]Q14Q!~3%!}r5!}`M!},/!|Y%!{{%!zd%!yT9!#6s2ZQ8PO5O4Q!x;+!wMG!s$/Q!#4L1a!#4L$a!#H?,!#`+$!#j_'6{Q1ifZ!#G],!$4f-!uj5!x3'!$eC+!#H?2S!|r,T!#iwG!$@v=!~`$^!#3@%^!#H?C!sU$_!#4V%_Q8!sU0!sX'8!$XW$Q8J!#483e!#48:QO3S8`!#48%cO2S8a!#H?9b!#45<aO!zs$b!#45/f!#45%c!#45<c!#H?Pg!#44P!#H?,!#5x-8c!#3x<c!#H?GcO3S8d!#H?18d!#H?&6_O!{7FO2S8e!$Um'!wA%fQ8!$Q601efg!#4#,g!#4#,!#Ub1t!sO'd!s2&Q8!w\&!#Ub-!#4#+!sT,!s2$!#4#'!#Ug,3Uf!%y3$f!%y2&S8!#UX0!$#<$fe!#3|%kO2S8!%D<&!uC$O2S8!$Kt,21!#I,$dfb!#?<'nQ!#V3+!#j[&7=Q1if[!#?<'oQ!#SV'!}z;!#VW$!zh%T!zC,U!#?<D!$C8$!$p=/!}a1!|1$q!|i&q!#?<'r!sX1L!sX3s!}d&s!wP+!$L3'!}g+!#Y9$Q8`!}g4f!}g;R!#H7'dO!#H7/uQ!}d/c!}d=bO!#H72g!}a&v!}a=d!#>p-wQ!#8BE\!}v4h!}xQOKS8x!#H7,!#3f-8v!}{=!ty$S8y!}~DdO3S8zO3S8!#PG$!~%+z!#>u'|Q6]O2!s$S!{c$Z!#H7+21!#=Y$dfd!{^+}!zt$|Q!{d+14Q7PQ1if]!{^+~Q1!$${1!{j4!#Q;$!xb%V!x@,W!{^D9!v8$!#;A0!{^1SO3S9!#4'%91!{^'9!#:D=!sX$!%ob%9!ze'eO2S9!uk%9!$_v'!se+N!se36!t?&6!{y4h!{y;TO3S97!t=&fO2S98!|#-9!#O}$!#;P+!|#<!|_$S9:!|&0i!|&%9;!|&=f!|&-9<Q!#:hEjfi!{tOOKS9=!#Gt7cO!~&09;!{}=!tt$S9>!{}DfO3S9?O3S9!#BQ$!{}'9?!{}'9AQ7!za%9BO!{rBS9!#xn01efi!#:q,i!#:q+9!zJ11t!sO'd!s2&Q!y]'!#O7-!#:q+!sT,!s2$!#:q&9!$H0,3Uf!&2b$f!&2a$S9GO2S9!$Gp0gO2S9IQ1ifg!sK&!uj$K!tl/!{<%LQ8kO2S9!#GB$!~04!}vM!}C/!|o%!|9%!zz%!yj9!#6n2^Q9=O5O4Q!xQ+!wcE!s$1!u9'{!s+$!#i/&7lQ1if^!#G4,!#Jf%!uN:!vA+!$c`'!#Gn2W!|l,X!#GnF!#=x$1!#4S7!~Z$!%cU$Q9N!#GnC!sU$O!#4P%OQ98O!#Gn597!sv&7!#423i!#42:UO3S9P!#42%!yX$Q!#Gn9f!#4/<eO!zo$R!#4//j!#4/%S!#4/<g!#GnPk!#4-P!#Gn,!#5r-9S!#3r<g!#GnGgO3S9T!#Gn19T!#Gn&7OO!zsFS9U!#Gl%21!#8K$VQ1dffQ24O2S9!#TN1efk!#4',k!#4',X!sO1t!sO'd!s2&Q9!${K$9!#~&-!#4'+!sT,!s2$!#4''Z!sT,3Uf!$FT$fj!#3^%[O2S9\!sH0iO2S9]Q1ifi!sK&^O2S9!$K#0!yv$`Q!#4F$!$K#&9VQ9WO2S9bQ14Q!#UT$!#iw'7}Q1if_!#?@&9cQ!#S7'!~+;!#Ux$!zr%X!zM,Y!#?@D!$cT$!$nd/!}k1!|;$!$Jq%9!$Jq'9!$Jq=!sX$!$Jq%9g!wR+!#LJ'!}q+!$Ub%9P!}q4j!}q;V!#Gx'hO!#Gx-9iQ!}n/g!}n=fO!#Gx2k!}k&j!}k=h!#>t-!%C5$!#80A`!~$4l!~&QOKS9l!#Gx,!#3p-9j!~,=!ty$S9m!~0DhO3S9nO3S9!$t7$!~3+n!#>y'pQ7!#i1V!~4%g!~4&qQ3MQ!#Py$8!#[6&8?Q1ifa!{I+rQ!#:d'!#Pm%!{U4!#Pg$!xM%Z!x',[!{IEsQ!#;63!{I1WO3S9t!zK&t!{I+uQ!{I<!sX$v!{I&v!zP&!~m$w!sb%!#v+'!se+N!se3!$g~%9!$g~4l!{d;XO3S9z!t=&jO2S9{!{j/|Q!{j/i!{j=!$NL$9}!{m0m!{m&~!{m=j!{m-:!#:]Gnfm!{_OOKS:!&X]7fgO!#Gc0~!{h=!tt$S:2!{hDjO3S:3O3S:!wo%!{h':!$F^&S:5Q7{!vK$:6O!{[@S:!$En1efm!#:\,m!#:\+:!%k%01t!sO'd!s2&Q!y[&:9!sO-!#:\+!sT,!s2$!#:\&:!$F-0l!#:\$l!tD+;!sE0!$MU$fk!#:V$:<O2S:=!tf/!{4$:>Q9^O2S:?!sA,2!yU$Q1dfh!#R~&:!#hJ$!~A-!~/M!}T/!}$%!|J%!{3%!y{9!#6j2bQ:1O5O4Q!xb+!wtC!s$3!u3'!%Z\/!$$E+!#Gu,!#JQ$!uO:!s`+!$bu'!#Gu2[!|~,\!#GuF!#=u$1!#4e7XO3S:!&hg%:A!#GuC!sU$B!yQ%:BQ9{O!#Gu6z!sv%9z!#4D3m!#4D:YO3S:C!#4D%kO2S:D!#Gu9j!#4A<iO!y`$E!#4A/n!#4A$:F!#4A<k!#GuPo!#4@P!#Gu-!#6+,:F!#4+<k!#GuGkO3S:G!#Gu1:G!#Gu&8!#]_ES:HQ3MQ9IQ9!y;11efo!#4%,o!#4%,!$|&01t!sO'd!s2&Q:D!sO%!sx/!#4%+!sT,!s2$!#4%'!#Su,3UfnO2S:LQ1ifn!#3e%MO2S:N!sK0!$9v$fm!sH&OO2S:!%m<0!y`$QQ!#4J$!%A&,21!#Hi$dfj!#4/'SQ14Q!#UL$!#iK-1ifc!#?J&:TQ1!#S6'!}|:!#U[$!zj%\!zE,]!#?JC:UQ1!$&H,!}c6!|3$!%B\$Q:V!#?J&:!$==1L!sX3!$nB$Q:X!w`+!$J/3:!&#3$Q:C!}i4n!}i;Z!#Gm'lO!#Gm-:ZQ!}f/k!}f=jO!#Gm2o!}c&[!}c=l!#>~-\Q!#8%Ed!}x4p!}zQOKS:]!#Gm,!#3h-:[!}}=!ty$S:^!~$DlO3S:_O3S:!%^;$!~'+_!#?''aQ8[O2!s$S!~8$G!~A$!|n'9!|d$e!{9+!#PL$[Q!#PR+!{E49!$:3,^!ws,_!{9E!#Q,$!#:v/!{91[O3S:!$$}$Q:d!{9+!%vX1L!sX3f!{9&f!z@&mO2S:g!sb%!#P23!zt0!se$!&:d%:i!{T4p!{T;\O3S:j!t=&nO2S:k!{Z/lQ!{Z/m!{Z=!|:$S:m!{]0q!{]&n!{]=n!{]/oQ!#:EErfq!{OOOKS:p!#G]7kO!}]0:n!{X=!tt$S:q!{XDnO3S:rO3S:sQ!{X0r!{X+tQ8j!vK%uO!{I>S:!$E>3q!#:X,q!#:X,!$E>3q!#:X,qO1Q!yY'!$E>8!sT,!s2$!#:X'!$E>0!&mz$fp!tD+z!sE0!$Aa$fo!#:R%{O2S:!$EL0!{2$}Q!#:m$!$EL0!&tK$f!&tJ&S;!w%$!#[s$!~?%!~,M!}R/!|~%!|H%!{1%!yy9!#6X2fQ:p!#G[$!x`'!wrA!s$5Q!#k,1!$#g'!#Fs+!#G}-!uI5!s`+!$V\'!#GU2_!|v,`!#GUF7!#U<=\O3S;!ys&;1!#GUC!sU$!sH$dQ;2Q:kO!#GU5:!%%1%:!%%14q!#4<:]O3S;!#<m&oO2S;4!#GU9n!#49<mO!yZ$5!#49/r!#49$;6!#49<o!#GUPs!#48P!#GU,!#5|-;6!#3|<o!#GUGoO3S;7!#GU1;7!#GU&9KO!zjBS;8Q3MQ9]Q9!%9X01efs!#3y,s!#3y+;9!sO1t!sO'd!s2&Q;!~$&!z3/!#3y+!sT,!s2$!#3y&;!#T70!&yj$fr!#3Z$;<O2S;=!sH0qO2S;>Q1ifq!sK&?O2S;!$;i,1G!y^%AQ:{O2S;B!sA,21f!$ZY$fn!#4#'CQ14Q!#UD$!#hz'9`Q1ifg!#?@&;DQ14Q!$2`$!}z;!#U:$!zh%`!zC,a!#?@C;EQ14!$_S1!}a1!|1$!&84$Q;F!#?@&;G!sX1L!sX3!%jg%;H!w`+!#L^'!s[';!$SK%;3!}g4r!}g;^!#GS'pO!#GS-;JQ!}d/o!}d=nO!#GS2s!}a&K!}a=p!#>t,;!$JD$!#7yAh!}v4t!}xQOKS;M!#GS,!#3f-;K!}{=!ty$S;N!}~DpO3S;OO3S;!#OR$!~%+O!#>y&;QQ9HO2!s$S!~8$[!$1<%:!|<$i!{3+R!zm$HQ!#P2+!{?4!#P+$!x7%b!wm,c!{3ESQ!#:n3!{31_O3S;!$E>$Q;T!{3+!#{n1L!sX3!%Ho$Q;V!z:&!~e$!%Xb$;!#uV'!se+N!se3!%Ty$Q;Y!{N4t!{N;`O3S;Z!t=&rO2S;[!{T/!#Nn$!#:}+!{T<!$\Y$;]!{W0u!{W&^!{W=r!{W/_Q!#:=Evfu!{IOOKS;`!#GM7oO!}W0;^!{R=!tt$S;a!{RDrO3S;bO3S;!#NA$!{R+b!{R+dQ9!$v@$;eO!{A<S;!#vj01efu!#:P,u!#:P,!$DV3u!#:P,uO1Q!yW'!$DV8!sT,!s2$!#:P'!$DV0tO2S;jQ1ift!#:-%kO2S;l!sK0!%fT$fs!sH&mO2S;n!tl/!{6%oQ!#:k$p!sA,2!yW$Q1dfp!#:P'qQ14Q!#[e$!#:V$!~1M!}V/!}&%!|L%!{5%!y}9!#6V2jQ;`O5O4Q!xd+!wv?!s$7!u#'_!u,?!v9+!$UY'!#G52c!|^,d!#G5G!&7d,!#4E2!~L$!':P%;r!#G5C!sU$!$Fe%;sQ;[O!#G55;!%#q%;!%#q4u!#3|:aO3S;t!#3|%!yC$u!#G59r!#3y<qO!y>$v!#3y/v!#3y%w!#3y<s!#G5Pw!#3xP!#G5,!#5d-;w!#3d<s!#G5GsO3S;x!#G52x!#G5&:=O!zL@S;yQ3MQ:QQ1ifk!y|$S;!&e&-GQ1efw!#3k,w!#3k,!yj11t!sO'd!s2&Q;u!sO%!#;Z-!#3k+!sT,!s2$!#3k'}!sT,3Ufv!{i%v!tD+~!sE0u!sE%u!#3e$<0O2S<!&=a/!y`$<2Q;mO2S<!%RP,21!#HA$dfr!#3e&<!sB$!#Tx$!#hR':QQ;zO2S<!$=2$\Q!}u>!#Tg$!zc%d!z>,e!#>{C<6Q1!$%L,!}\6aO3S<!$:A%<!$:A&S<!&e<1L!sX39!w%%<9!wS'<!#Kj'!}b+!$%#%;t!}b4v!}b;b!#G0'!'E2/S<;Q!}_/s!}_=rO!#G02w!}\%<<!}\=!'CH,S<=Q!#7XEl!}q4x!}sQOKS<>!#G0-!#3a,<<!}v=!ty$S<?!}yDtO3S<@O3S<!&?B$!}|'<@!#>\&<BQ:;O2!s$S!~5&l!~5%<C!~H$!wf$!#OY%!{14!#OS$!x%%f!w_,g!z}E!#P4$!#:[/!z}1cO3S<!&o8$Q<E!z}+!%i~0!z}0!sX$G!z}&G!z+&uO2S<H!sb%!#O93!z`0!se$!$dI%<!$dI4x!{@;dO3S<!&,n$nfvO2S<L!{F/MQ!{F/u!{F=!&JC$<N!{I0y!{I&O!{I=v!{I/PQ!#:&Ezfy!{;OOKS<Q!#Fz7sO!}I0<O!{D=!tt$S<R!{DDvO3S<SO3S<!#Mn$!{D+S!{D+UQ:N!vK%V!{/9O2S<!$CX3y!#:3,y!#:3+<!$CX3y!#:3,yO1Q!yU'!$CX8!sT,!s2$!#:3&<!$CX0!&+h$fx!#9l%[O2S<!$CX0wO2S<]Q1if!'r8$S<^O2S<!$CX0!{4$`Q!#:T$!%gY0t!#:9$t!#:9'bQ14Q!#[2$!#h9':}Q1if!'[~&S<!#g9$!~AF!}f/!}:%!|\%!{E%!z59!#6X2nQ<QO5O4Q!xt+!x-=!s$9!ty'!u#:!vE+!$Tk'!#G+2g!|h,h!#G+F8!'-e1E!~V3!#tr%<d!#G+C!sU$e!#4L%eQ<LO!#G+5<K!sv&K!#4-3y!#4-:eO3S<!#uh&!y\$g!#G+9v!#4'<!#>%%h!#4'/z!#4'%i!#4'<w!#G+P{!#4&P!#G+,!#5n-<i!#3n<w!#G+GwO3S<j!#G+1<j!#G+'!%s7?S<kQ3MQ:LQ:!%,;01ef{!#3k,{!#3k,!#;/01t!sO'd!s2&Q<!#t2$<!$L}-!#3k+!sT,!s2$!#3k'!#Rv,3UfzO2S<oQ1ifz!#3I%pO2S<q!sK0!$D&$fy!sH&rO2S<s!tl/!yZ%tQ!#4-$!$E`,21!#H&$dfv!#3k'vQ14Q!#TM$!#g}';AQ1ifo!#3k'wQ14Q!$1:$!#T7%!}v4!#RB$!zd%h!z?,i!#?-D!$=H$!#sT/!}]1!|,$!$Fo%<!$Fo&S<!#Kz0!}`0!sX${!}`&{!w`+!#KZ'!}c+!'oZ%<f!}c4z!}c;f!#G,'xO!#G,/}Q!}`/w!}`=vO!#G,2{!}]&!$Gd=x!#>b,=!$@gGp!}r4|!}tQOKS=1!#G,,!#3b-<!$Gi=!ty$S=!$GiDxO3S=3O3S=!wZ%!}}'=!$Gi'=5Q:zO2!s$S!~8${!~A$!#O?$!zy4!#O@$!wq%j!wO,k!zmD=6Q!#:L3!zm1gO3S=!#Nt%=!#Nt'=!#Nt=!sX$!#Nt%=9!yt&yO2S=!}6%=!#s<'!se+N!se3!&9o%=<!{04|!{0;hO3S==!t=&zO2S=>!{6-=?Q!{6/y!{6=!{n$S=!&8z0}!{9%=!&8z=z!{9/BQ!#9sE~f}!{'OOKS=C!#Fu7wO!}90=!&97=!tt$S=D!{4DzO3S=EO3S=!#LP$!{4+E!{4+GQ;=!vK%!#oL9S=!$BC1ef}!#:-,}!#:-+=!$C=1t!sO'd!s2&Q!yS'!#6X-!#:-+!sT,!s2$!#:-&=!&87,3Uf!%vw$f|!tD+M!sE0{!sE%{!#:$$=NO2S=!%XU0!{+$PQ<rO2S=!%ey0x!#:$$x!#:$&=RQ14Q!#Zh$!#gU';oQ1ifq!#:$&=SQ14Q!$0h$!~9A!}^/!}2%!|T%!{=%!z,9!#6@2rQ=CO5O4Q!xl+=!#tLQ!ts'!ty4!v?+lO2Q<CO!#F`,k!|S,l!#F`F9!&\x1E!~A3!#t,%=T!#F`C!sU$!&HV$Q=UQ=>O!#F`5=!'AU%=!'AU4}!#3q:iO3S=!#t{&{O2S=W!#F`9z!#3n<!'CG$=X!#3n/~!#3n%Y!#3n<{!#F`Op+01@!#3pP!#Fc,!#5\-=Y!#3\<{!#FcG{O3S=Z!#Fc1=Z!#Fc&;n!z8=S=[Q3MQ;>Q;?!x,01e!uX$!#3\+!s5&!~A+!%9O1t!sU-d!s5,Q=!#sT$=!#cF-!#3e'!sZ1!s5'!#3k'!'Z[0!%wy$f~!tP+_!sE0}!sE%}!#3k%`O2S=!'230!yg$bQ!#4-$!%z5,21fz!#3k$z!#3k'dQ14Q!#TB$!#g['<!t/$s!#3k'eQ14Q!$0W$!#T+%!#3w3<!$G@,l!zL,m!#>~DfQ!#G`'1!}j8!|:$!'3>%=!'3>'=!'3>=!sX$!'3>%=i!w`+!'3>3=!$PQ%=V!}p4~!}p;j!#Fm'|O!#Fm-=!$o/$!sf'{!}m=!xb$!}j/!x|$!}m&!'3A=|!#>]-!'3AGt!~&7A!~/TOKS=!'3G-!#3x-=!'3G=!u#$S=!'3GD|O3S=pO3S=!'3G0=!'3G'=rQ;lO2!s$S!~M$<!~V$!z|4!#O'$!wt%n!zp,o!zpEsQ!#:U3!zp1kO3S=!#mh%=!$oi'=!$oi=!sX$!$oi%=!$oi&}O2S=!$i4$=!$oi@!se$!#Ox%=!$oi3!xd$!{6;lO3S=!$ol&~O2S=!$ol-=|!{<0}!{<=!{t$S=}!{?3B!{?&!#O1=~!{?->!#:1J!t'%!{7UOKS>!$o{8!$fA%!{@+!#O8=!u$$S>!#O8D~O3S>3O3S>4!{@0>!#O8'>5Q;~!vZ$>!$k,7S>!$oq2!uo$!#:M0B!#:M+>!$ow2!sU-d!s5,Q!yo&>!$o}7!sZ1!s5'!#:M&>!$p'/!wI$!t[$!y~%!tV';!sK3@!sK+!'m1$S><O2S>!$p70}O2S>>Q=`O2S>!$p70!+\3$f|!#:Y&>!~'$!#[0$!#g{'<`!#{Q$!#:Y%>AQ14Q!$0]$!#Zr%!~g:!~4/!}`%!}&%!{h%>!#V`GvQ>!#Uv$!y0+>!$pIR!tm&!ts-!v9+!$SV'!#g%2o!#4l+p!#GGF!$gc-!#4i2lO3S>!&9`%>B!#GGC!sU$C!y>%>CQ=!$om7=!$om%=z!#4H6B!#4H:mO3S>D!#4H$!yV&S>E!#GM9~!#4H<}O!xx$F!#4H2C!#4H$>G!#4H;!tD&!#GSQDp!#4M[!#G_-!#6H,>!&9a<!tq7!#497!sO%3S>H!#Ge1>H!#Ge&<!%Yu;S>IQ3MQ;jQ;k!xI0!#4,$D!#4<0D!#4<,!#TD2!sU-d!s5,Q>E!sU%!#TJ7!sZ1!s5'!#4<'!#TP/!wB$!#3o'!'lA$S>MO2S>N!sN3BO2S>O!sQ&!'{3$S>PO2S>!&d4/!w%&S>RQ!#4`$!'1{,21!#H|$df~!#4E'TQ14Q!#UM$!#hU'<t!#u]$!#4E&!$<&$~Q!#U7+!#4Q3=!%Z6,p!~@,q!#@-C>VQ1!#uw,!~C6!|h$!'%V$Q>W!#@-&>!#y,0!~F0!sX$!&RY$Q>Y!wu+!#x`'!s['>!%sJ%>D!~I7C!~I;n!#G{&!|?$O!#G~->[Q!~F-!wR$!~I=~O!#H%5D!~F&\!~F@A!#?k-]Q!#8<Ex!~[7Ep!~`_OKS>^!#H8,!#4c->\!~c@!u6$S>_!~fGAO3S>`O3S>!#PF$!~i+`!#?|'bQ<\O2!s$SQ;jQ<0Q3M!{<0=!'\B,r!{0,s!{0EcQ!#;M3!{01oO3S>!#zP%>!$pD'>!$pD=!sX$!$pD%>f!z4,!~k$!#o~$>!$pG@!sh$!$pG%>i!{N7E!{N;pO3S>j!tC,CO2S>!$pM->l!{T3B!{T<!|:+S>m!{Z3F!{Z&n!{Z@C!{Z/!$pYFp+0!#5f$Fp!{R`OKS>!$pq7p!#:m%!}{->n!{^@!u:$S>q!{^GCO3S>rO3S>!$pz0>!$pz'>tQ<!$F}$>!$l-5S>!$pp2!v&$!#;D0F!#;D,!$pv2!sU-d!s5,Q!z6'!$p|7!sZ1!s5'!#;D'!$q&/!w\$!#;D'!+7d'>z!sK3D!sK+!+,r$S>{O2S>!#9&/p!{|'}Q!#;\$!$q9/p!#Im&d!s0$!#;D&?!wI$!#\~$!#iq'=P!#}6$!#;D%?!~z$!$2K$!#I/$!#;P4!#3:$!~_/!~3%!}R%!|5%>!$qQGzQ>!$qQ$!y:+>!$qQR!tg%!$G:1!#U6$ft!#H]3s!#59+t!#H]F;!#^:=pO3S?!t+$iQ?2!#H]C!sU$!%gm%?3Q>!$pu7>!$pu%>j!#4j6F!#4j:qO3S?4!#4j+DO2S?5!#H]8!|{$!#4g?BO!xx$6!#4g2G!#4g$?7!#4g?D!#HcSHp!#4ig!#Ho,!#6s-?7!#4R?D!#HoJDO3S?8!#Ho1?8!#Ho&=!%Zv9S?9Q3MQ<]Q<!$qF2!ur$!#4O0H!#4O+?!$x00!#4@$H!#4O0HO1Q?5!sU%!#U&,!#4O0H!#4O0H!#4O+?!%-r,!#4&$G!#4&'!+ET'?=!sK3F!sK+!+-D$S?>O2S?!#l%/!vy&S?@Q>{O2S?!'b7,!#4O$C!#4O'C!#4O'BQ14Q!#Vt$!#jU'=b!#w]$!#4O&CQ14Q!$3+$!#V^%!#4[3!#VX$!~P%t!~P,u!#@cC?DQ1!#ww,!~S6!|x$!$I^%?!$I^'?!$I^=!sX$!$I^%?G!wu+!&<13?!'jk%?4!~Y7G!~Y;r!#Hm-EO!#Hm-?IQ!~V2D!~V@CO!#Hp5H!~S&J!~S@E!#@<,?KQ!#8IE|!~h7Ip!~mkOKS?L!#H|,!#4|-?J!~p@!uB$S?M!~sGEO3S?NO3S?!#<>$!~v+N!#@D&?PQ=MO2!s$SQ<]Q<[Q3M!{E&!#QL$!{9%!#yH,w!{9EQQ!#;f3!{91sO3S?!+%_$Q?R!{9+S!{9=!sX$!'SM$Q?T!z=,FO2S?!&`K$?V!{F3!zt0!sh$!#RD%?W!{W7I!{W;tO3S?X!tC,GO2S?Y!{]/Z!{]3F!{]@!#S6$?[!{`3J!{`&!#QR@G!{`/!#QR7!{N6K!t-$p!{XlOKS?^!#I&:DO!~50?!#Qb@!uF$S?!#QbGGO3S?`O3S?!#Qb0?!#Qb'?bQ=!'/s$?!'gE3S?!+,g0!#;H$J!#;W0J!#;W,!#PH0!#;H$J!#;W0JO1Q!z@'!$sS-!#;W/J!#;W0J!#;W,!+V7/p+01I!#;2'!+KS'?h!sK3H!sK+!+<w$S?iO2S?!$NL/p!|-'kQ!#;u$!$H2,2!zF'!#;W%E!#;W'mQ14Q!#^1$!#kS'>>!$#I$2:O2S?nO2S?oQ14Q!$4^$!#]s%!#;f3!#3G$!~l/!~@%!}_%!|B%?!#YRG~Q?!#XV$!y;+?!'liQQ!$VK-1G!$Vm+!#H}2w!#5@+x!#H}G!&[`=tO3S?!,/B%?!,/BC!sU%!,/A%?qQ?YO!#H}5?!%~L$Q?X!#4q6J!#4q:uO3S?r!#4q+HO2S?s!#H}<G!#4n?FO!yA$t!#4n2K!#4n%u!#4n?H!#H}SLp!#4ps!#I1,!#7--?u!#4Y?H!#I1JHO3S?!,-^2?!,-^'>!$sL7S?wQ3MQ<oQ<p!xc0!#4G$L!#4V0L!#4V,!'=;2!sU-d!s5,Q?!sU&!'=A7!sZ1!s5'!#4V'!#V33K!#41'K!tV+{!sK3J!sK+!+Jn$S?|O2S?!$t?,!x2%!zN$~Q?iO2S@0!sD,!#4V$G!#4V'G!#4V&@1Q14Q!#WI$!#kg'>R!#yI'!#I2%@!{@$!$5I$!#W,%!#4b3?!&=Q,x!~],y!#@wC@!xM$<!$Ks=uO3S@!#H4%@!#H4&S@!'ue1L!sX3!,,B%@6!wx'@!#~4'!~f+!%#E%?r!~f7K!~f;v!#I2-IO!#I2-@8Q!~c2H!~c@GO!#I25L!~`%@9!~`@I!#@P,@:Q!#8PDp!#\C$!~x5Mp!~}wOKS@;!#IA-!#5@,@9!#3$?!uQ$S@<!#3'FIO3S@=O3S@!+5j0@!+5j'@?Q>!$tVV<oQ=NQ3MQ!#Qr$!{B%z!{B,{!{BE!$&,,!{B9wO3S@!%oI%@!%oI&S@B!{B=!sX$!#~]%@C!zF,!u`$!%dq$@!'9I3!z}0!sh$!%ES%@F!{`7M!{`;xO3S@G!tC,KO2S@H!{f/!#Qr3J!{f@!+^D$@J!{i3N!{i&K!{i@K!{i/!%Dp7!{T6O!t-$p!{^xOKS@M!#IG:HO!~J0@K!{j@!uR$S@N!{jGKO3S@OO3S@!%EL0@!%EL'@QQ>!$t|$@R!{M1S@!#P@0!#;^$N!#;m0N!#;m+@T!sU1t!sU-d!s5,Q!zJ'!%D5-!#;m/N!#;m0N!#;m+@!&i#,!#;H$M!#;H'M!tV+W!sK3L!sK+!+;b$S@XO2S@!':,/p!|8'ZQ?|O2S@!%{W,2!zP'!#;m%I!#;m'\Q14Q!#^g$!#l>'>}!$$t'!#;m&]!s>$;Q!#^K+!#;y3!#3Q$!~v/!~J%!}i%!|L%@!%LzFp+01CQ@!%L;$!y<+!xK3!s$C!#51/{!#51+|!#I+F!$la-!#5-2xO3S@!&g8%@!&g8D!sU$!&g8%@_Q@HO!#I+5@!#cl$Q@G!#4b6!+|j;yO3S@`!#4b+LO2S@a!#I+<K!#4_?!&q-$@b!#4_2!+||%@c!#4_?L!#I+SPp!#4a~x!#I8,!#7'-@c!#4J?L!#I8JLO3S@!&h'2@!&h''>!$uX5S@eQ3MQ>>Q?!#fN0!#48$P!#4G0P!#4G,!%Jd1t!sU-d!s5,Q@!&cG$@!%Jj-!#4G/P!#4G0P!#4G,!#VA3O!#3z'O!tV+i!sK3N!sK+!,3j%@jO2S@!$7]/!vu&S@lQ!#4e$!&h8/p!#JI&d!s0$!#4G'!v@$!#WW$!#l6'?@!#y}'!#4G&oQ14Q!$6k$!#W;%!#4S3?!&>|,|!~g,}!#@rDpQ!#z6-!~j6!}7$!&hA%@!&hA'@!&hA=!sX$!%HZ%@s!wx+!&hA3@!&hA%@`!~p7O!~p;z!#I6-MO!#I6/!&hG/!w[$!~m@!#5-%!~j1P!~j&v!~j@M!#@K-!&hSFp!#\Q$!#3&4Qp!#3/~fzfyOKS@!&i4-!#5V-@v!#32?!u]$S@y!#35FMO3S@zO3S@!&i:0@!&i:'@|Q>!$vkV!#_c$~!#_c$@}Q3M!{R&~!x$0!+uqCS@~Q!#u<-!{U6{O3SA!+_o%A!+_o'A1!{U=!sX$!y^$dQA2!zY,NO2SA3!se%4!{b3!{80!sh$!+Rd%A5!{s7!+vC;|O3SA6!tC,OO2SA7!{y-A!#R13N!{y@!+vY$A9!{|3!+v\%A:!{|@!+t~,SA;Q!#;kH!s'$Rp!{q~!{q%OKSA<!#IU:!%6%%!uk'A:!{}@!u^$SA=!{}GOO3SA>O3SA?!{}0A>!{}'A@Q?!$w\$AA!{^/SA!#PX0!#;{$R!#<20R!#<2+A!&iU1t!sU-d!s5,Q!zT'!&i[-!#<2/R!#<20!,&`+SA!&if,!#;e$Q!#;e'Q!tV+F!sK3P!sK+!,:7$SAGO2SA!&ic,!x8%!|B$IQ@jO2SA!$LX,2!zZ'!#<2%!,'<&SAKQ14Q!#_3$!#li'?k!$%`'!#<2%ALQ14Q!$7\$!#^o%!#<>3!#^f$!#3$-!~T%!}s%!|V%!{:9!#885GQA<O5O4Q!y:+!xI1!s$E!tX'!#_A=!~[$!#Ms$QAM!#HuC!sU$!+{_$QANQA7O!#Hu5A!&uK%A6!#466!+xK;}O3SAO!#46+PO2SAP!#Hu<O!#43?!#RJ$AQ!#432!+x]%AR!#43?P!#HuSTp!#45~!#45/!#I%,!#6c-AR!#3v?P!#I%JPO3SAS!#I%1A!%LE&Q?j!y}3SATQ3MQ>!$;y=!xJ$!'fu%A!'fu'A!'fu=!sX$!'fu%AWQA!+r_$A!%rv3A!-5?%AO!z'7S!z';~O3SAY!z',!y&$Z!#;;-!$RA3P!z-@!+q&$A\!z-3T!z-&]!z-@Q!#;;-^!z1JUp!z6~!z64OKSA_!z7,!|g-A]!z7@!uR$SA`!z:GQO3SAaO3SAb!z=1a!#;/'cQ?!&`'$Ad!zA/!$#J1ep+01T!#;,0T!#;,,!#P96T!#;,0TO1!z5+!#P9;T!#;,0T!#;,,!#P93S!#:`'S!tV+!#P93R!sK+!,4&%AjO2SA!#P93PO2SAlQ!#;K$!#P93O!#;,'O!#;,'nQ14Q!#^K$!#s@'?~!$%6'!#;,&o!s>$!~&$!#^/%!#;93!#]~$!|#+A!{W0B!#GhCApQ!#Q2'!~a%!~5%!}%%!{e9!#;f5IQA_!#;f$!yq'!y$/!s$G!#4a?~O3SA!#Qk%Aq!#;`C!sU$!%k>$QArQAZO!#;`6!&$B%AY!#4[6!,%q:p+!$gL$As!#4^+RO2SAt!#;c<Q!#4[?!{<&u!#4[2!,&/%A!#Qn@R!#;cSVp!#4]~!#4]5!#;i-!#79,A!#Q`@R!#;iJRO3SAw!#;i2w!#;i'}!y~1SAxQ3MQ>OQ>!%$/0!#4F$V!#4U0V!#4U,!'Bf0!#4F$V!#4U0VO1QA!%ek$A!,[<7!sZ1!s5'!#4U'!$#S3U!#40'U!tV+|!sK3T!sK+!,6D$SA}O2SA!$1=/!vq&SB0QAjO2SB!#R`,!#4U$Q!#4U'!,$}&SB!#Gi$kQ!#4['14Q@Z!$%5'!#4U%B!wB$!$78$!#^=%!#4a3@!#]h+p+01C!{Q0!,$VCSB!tI$!$n50!#3%/p!}N&B!#S~%B!#S~&SB!+6i0!#3/-!s[+7!wW%B7!x+'B!$~c'!#35'!+lh%As!#356U!#35=A!#]w-SO!#]w-B!'>?/!wj$!#32?QO!#]w5!,${%B!#Ty@!,#E,SB!#LeJK!#3G6Wp!#3L~!#3L8OKSB<!#^1,!#6,-B!#U2@!uo$SB!#U2GSO3SB>O3SB!#U20B!#U2'B@Q?{O2!s$SQ>OQ>MQ!,B8-!z|3BO3SB!$#c%B!$#c'BB!z|@!s[$!$#f%B!$#f,TO2SB!#xB$B!$#f?!sk+!$#i%B!$#i7W!{E>CO3SB!$#l,UO2SB!$#l-B!$#l3T!{K@!|1$SB!$#l3X!{N&!$#l@U!{N/!$#lJY!t-$p!{C~!{C5OKSB!$$+;!,%c1B!$$+@!uj$SB!$$+GUO3SBOO3SB!$$+0B!$$+'BQQ@!%CW$B!#z_'SB!$#~6X!#;s0X!#;s+B!$#~6X!#;s0XO1Q!zb'!$#~;X!#;s0X!#;s+B!$#~3W!#;N'W!tV+!$#~3V!sK+!,2t%BXO2SB!$#~3!|P$ZQA}O2SB!$#~3S!#;s'S!#;s'\Q14Q!#^B$!#sT'@l!$%;'!#;s&]Q14Q!$>U$!#]~%!#<#3A!/;R'!|=$E!{m0F!#;sD^Q!#JC'!#3F$!~b%!}?%B!$$_JMQB!$$_$!yo+B!$$_R!#4lACO3SB!$#O%B_QB!$#O7B!$#O%B!$#O7X!#4H=DO3SB!$#R,VO2SB!$#R=U!#4E?!,%D$B!$#R3!,%G%B!$#R@V!#HvSZp!#4G~!#4G8!#Hy,!#6~-B!$#g@V!#HyJVO3SB!$#g2B!$#g'@!'<l/SB!'hR+!#;s3!xI$fO2SBg!y2$!%p]$SB!+>\1ep+01Z!#4T0Z!#4T,i!sU1t!sU-d!s5,QB!#{9$B!$VJ-!#4T/Z!#4T0Z!#4T,!#V',!#4/$Y!#4/'Y!tV+l!sK3X!sK+!,6<$SBmO2SB!$&b/!wA&SBoQ!#4r$!&K]/p!#J\&d!s0$!#4T'qQ14Q!#Wi$!#kv'AI!$%H'!#4T&rQ14Q!$7<$!#WM%!#4`3A!#II0G!{|0!,$kCSBsQ1!$%_,BgQBhO2SB!,5f<p!xg'!,5i%Bu!w`+!%#]'!#3<'!$#s%B!$#s7Y!#3<=E!#H}-WO!#H}/!#~W$!so-V!#39?UO!#H}5!,$b%Bx!#36?!,#+,SByQ!#7XHO!#3N6[p!#3S~!#3S8OKSBz!#H},!#64-Bx!#3S?!uo$SB{!#3VFWO3SB|O3SB!#_&$!#3Y'|!#@Z'~Q@iO2!s$SQ!#3]$!#3|2EO!&e^$SC0!#IA0!zc2FO3SC!~p&C1!yd,XO2SC!t/$SC3!zp3!zF3!sk$!$S/%C!$t=7[!{+>GO3SC5!tI,YO!{//C6!{/3X!{/@!#D=$C7!{23\!{2%C8!{2@Y!{2-C!+:h7!zu6]!t-$p!{#~!{#5OKSC:!#Ha:!,%61C8!{,@!uj$SC;!{,GYO3SC<O3SC=!{,0C!+;\'C>QA!$b@$C?!z`%SC!%=K0!#:z$\!#;10\!#;1+C!,aJ1t!sU-d!s5,Q!z]'!#C?-!#;1/\!#;10\!#;1+C!$$=,!#:d$[!#:d'[!tV+D!sK3Z!sK+!,2?%CEO2SC!$}c/p!|K'GQBmO2SC!$#P,2!z`'!#;1%W!#;1&CIQ14Q!#^E$!#kz'A!#H_&!+Q'&SCJQ14Q!$=~$!#^%%!#;=3!#]x$!|;+I!{k0J!#;1CC!$$d$!&=o<p!~N'!$Ld$QCL!#UV&CMQ14Q!#34$!}l%C!+D:Fp+01QQC!+CS$!zD+!yS'!s$KQ!#4T4C!#_F%C!$4F7\!#4@=HO3SCN!#4@+ZO2SCO!#H\<Y!#4@?!+['$CP!#4@2!,%C%CQ!#4@?Z!#H\S^p!#4B~!#4B8!#H\,!#6y-CQ!#4$?Z!#H\JZO3SCR!#H\1C!+?>&QA!#H\,SCS!#HZ,L!xG6TO2SCUQ1dQCTQCOO2SC!+?O2p+01^!#4O0^!#4O,!+?U2!sU-d!s5,!t&$O2SC!+?[7!sZ1!s5'!#4O'!+?a/p+01]!#4&']!tV+Z!sK3\!sK+!,66$SC[O2SC!$v</!w?&SC]Q!#4m$!%8u,!#4O$Y!#4O'!,$h&SC_Q14Q!#Vy$!#kt'B0!#yi'!#4O&`!sG$FQ!#V]+!#4[3B!#xT0K!{z0!,$aCSCaQ1!#z$,!#4O8!xV$!'U{$QCb!#4O'!%{E&CUQCVO2SC!%#7'!#3:'!'u[%CN!#3:6]!#3:=I!#HZ-!w<$e!#@T-fQ!#3:1Z!#3:?!$y4%!#370!,$[%Cg!#37?!+~},SChQ!#7#H!#3O7_p!#3T~!#3T8OKSCi!#H],!#65-Cg!#3T?!uo$SCj!#3WF[O3SCkO3SC!#R-$!#3Z'k!#@V'mQA!#H]V!#3`$!#4#2IO3QCeO2SCn!#H]&!zz+!y_2JO3SC!+[B%Co!zE7_!zE>K!zE/]O!#Gp/p!zB3\!zB@[O!|C$q!zE3`!zE&r!zE@]!zE/sQ!#:YHa!t-$p!z:~!z:5OKSCt!#Gp:!,$'1Cr!z@@!uj$SCu!z@G]O3SCvO3SCw!z@1!%#M&SCxQA!%|8$C!&7D$C!&sP2p+01`!#:E0`!#:E,!&sV2!sU-d!s5,!yE,\O2SC!t@&!#6^-!#:R/`!#:R0`!#:R,!&sP/p+01_O2SD!#8s&!,#e%D1O2SD2!sQ3^!#:X'!,3=%D3O2SD!#7D/!tr'D5QC[O2SD!#{u,2!zq'!#:X%[!#:X&D7Q14Q!#\}$!#jY'B!#~W&!+Pm&SD!$GK$iQ!#\a+!#:d3B!'<F+p+01M!{|0N!#:XCD9Q!$$'-!#:X8JO3SD!/$=%D:!#:X&D;!s[1L!s[6<!w]%D<Q!x2&D=Q14Q!~T%!}89!#8W5UQCt!#HX$!{+'C!,8XMO2O2Q!#3n4]!#3n?!'0w$D>!#3n2!,$<%D?!#3n?^!#GFSbp!#3p~!#3p8!#GF-!#6O,D?!#3V?^!#GFJ^O3SD@!#GF1D!&uG&QBY!wc'SDA!#[U0!#951LO3SD!%~1%D!,8k'DC!x=0a!#9v=M!#9v-_O!#9v'SD!+?>1ep+01b!#4k0b!#4k+D!,`I1t!sU-d!s5,!t:,^O2SD!#Vw$D!'Ee-!#4k/b!#4k0b!#4k+D!+?d/!u\$!#4@'a!tc+I!sK3`!sK+!,&_$SDJO2SD!&_W/!tl+LQ!#5'$!#>>,!#4e$]!#4e'!,$I&SDNQ14Q!#VY$!#jj'Bo!#x^'!#4e&OQ14Q!$5~$!#V=%!#4q3!#V4$!x++O!|s0!,$BCSDPQ!#xu-!#4e8!yN$!-YP%D!-YP&SDR!s[1L!s[6!#z=$QDSQ!x+'!#|~&DCQDDO2SDUQ!#3V1^!#3V?]O!#Gb5!,#_%DV!#3S?!+~%,SDWQ!#61HW!#3k6cp!#3p~!#3p8OKSDX!#Gb,!#6Q-DV!#3p?!uo$SDY!#3sF_O3SDZO3SD!$#R$!#3v'!&MR&SD\QBWO2!s$SQ!#3n1b!#3n=NO3SD]!~],`O2SD^!#3t+_Q3M!ss0`!yJ@!%PB$D`!yM3d!yM&a!yM@a!yM/bQ!#9}He!t-$p!yB~!yB5OKSDc!#Fj:!+~91Da!yH@!uj$SDd!yHGaO3SDeO3SDf!yH1e!yH+gQB!'l3$DhO2SD!#{41!vJ%!#8{0d!#8{,!#c50!#8l$d!#8{0dO1QD!uY$SD!#4z-!#8n/d!#8n0d!#8n,!#{>3cO2SDm!#77%!+rQ%DnO2SDo!sQ3bO2SDp!sQ&!,/R%DqO2SD!$z&/p!{-'sQ!#9=$!#yV,2!ze'!#8w%_!#8w'uQ14Q!#[%$!#hX'CG!#}%'!#8w&vQ14Q!$3&$!#Ze%!#9'3C!-U;+p+01Q!{p0R!#8wDwQ1!#}@,!#8w8!}n$!-1_%D!-1_&SD!+fw1L!s[6!&Vl$QDz!x5+!#LN'!s^'D!#^c$QD]!#S=6c!#3U=O!#@E-aO!#S=-D!vF$!~59!#8\5YQDcO5O4Q!|%+DhO2!s$OQ!#3IKfp!#3N~!#3N8!#FH,!#6,4!,%'$!#3>?b!#FRJbO3SD}!#FR2}!#FR&C!->4%SD~!#fn,!xE2PO3SE0O2SE1Q1iQE!${\$SE!$YG0!va%f!#3e0f!#3e+E3!sU1t!sU-d!s5,!yW,bO2SE!}U%E!%OT-!#3r/f!#3r0f!#3r+E!#R6,!#3G$eO2SE7!~2&!+rG%E8O2SE9!sQ3dO2SE:!sQ&!,$:%E;O2SE!'~o/!tu+=QDqO2SE!,]n/p!#F~&!yn$!+}u&SE?Q14Q!#TC$!#g{'C]!#uj'!#3r%E@Q14Q!$2H$!#T#%!#3~3!#Sv$!}R+S!y]0!+}nCSEAQ1!#v%,!#3r8!xl$!#L;%E!#L;'E!,^$<!s[+!,^'%EDQ!x5'!$Jx,E1QE!#3b2e!#3b=QO3SEF!y4,cO!#3e-EGQ!#F\1b!#@8?aO!#F\5!+}|%EH!#@5?!+|F,SE!$Kp$!#4~D[!#4#6gp!#4+~!#4+8OKSEJ!#F\,!v62`!v61EH!#44?!v%$SEK!#47FcO3SELO3SE!#Nw$!#4:&EL!#@L&ENQCDO2!s$SQ!#4D%!$Q>$SEOQ3M!#8EF!||$hp!wN~!wN5OKSEP!wB;!+zj3p+01h!zR&!#xQ@e!wO%!'@A%SES!wRAeO3SETO3SEU!wR1!+c6&SEVQCZO!}j$!'Ez2!td$!#840h!#84,!'F$2!sU-d!s5,!}~,dO2SE!,s<$E!#w0,!#840h!#840h!#84,!,8J/p+01!&nV$!s0$!tc+\!sK3fO2SE!#6q&!,+A$SE^O2SE!%&M/!to+`Q!#8L$!'FM/p!{i%!#8-%c!#8-'bQ14Q!#Wd$!#eQ'D5!#yI'!#8-&cQ14Q!$/E$!#WH%!#8:3!#W?$!#5&'U!y10V!#8-DdQ1!#y`,!#8-8RO3SE!+cG%E!+cG'E!+cG<!s[+!+cJ%EgQ!x/'!&Hu?!s^+!&Hx%E!&Hx7g!#8R=S!#E6-eO!#8O/jQ!#8O1d!#8O?!+yc1E!$+m@e!#8B-!&s]$!#8BD]QE!,>#$!}N'QE!#T}QQ!~#CfO3SEl!#Cd1El!#Cd&D!zO&mQ3M!sl>gO3SEnO3SE!+cp0E!+cp'EpQD!sp$!%UJ0!~\%j!~k1j!~k-!%I[0!~\%j!~k1j!~k/!}M$!sb&!$IM-!~k0j!~k1j!~k-!&r-,!~F%iO2SEv!}1&!+nD%EwO2SEx!sQ3hO2SEy!sQ&!+|A%EzO2SE!#r`/!tu&Q!#34$!$pi,!~n%e!~n+e!~n+}Q14Q!#Q[$!#cZ'DL!#q_'!~n'!}]$!$,d$!#Q?%!~z4!#Q6$!{I+W!~n0!+yvCSF0Q!#qv-!~n9TO3SF!x@&F!,/Q'F!$|+<!s[+!&Fe%F3Q!x2&F!~k+!~n;!s^$!$8p%F!$8p7i!~n>U!~n/gO!~n/F!$F/3f!~n@eO!#<k5!+zM%F!&Fy@!+xo,SF!%GT$!~{E_!#?y6k!tC$p!#@'~!#@'3OKSF9!#D?<d!v61F!&G}@!v%$SF:!#D?+EoQEqO2!s$QQ!#471!#4`3hO!-01'DKO2SF;Q3M!sV>iO3SF!$GC'F=QD!'?k2p+01l!#4w0l!#4w+F>!sU1t!sU-d!s5,!zK,hO2SF!-Me$F!$HF-!#4w/l!#4w0l!#4w+F!$HK,!#4L$kO2SFB!#3:%!+he%FCO2SF!$GF3!&P[$!s0$!sN&EO2SF!$GF3hO2QEzO2SF!#rH,!#4t$g!#4t'g!#4t&FH!x=$<Q!#4z'14QDs!#qn'!#4t%F!vw$!$$$$!#RA%!#5$3!#R8$!}O+Y!}&0Z!#4tDJQ!#r,-!#4t8VO3SF!']?%F!']?&SFL!s[1L!s[6!0N2%FMQ!x/'!&ne'!#4t:!s^$!%?q%F!%?q7k!#4t=W!#4t-iO!#4t/!'c:$!so-h!#4t?!+rd1!vp%l!#4t%!#@q@i!#4t-RQ!#4tHa!#4t6m!tC$p!#4~~!#4~3OKSFS!#4t<!,$c1F!#Md@!v%$SFT!#R55F<O3SFUQ14QF=QDIO2!s$S!s^$rQ3MQDmQD!%iZ6n!#450n!#45,!$GH1t!sU-d!s5,!yd,jO2SF!$Z&$F!$F~;n!#450n!#45,!$F~3m!#3b'm!tc+!$F~3l!sK+!+v]$SF[O2SF!$F~3jO2Q!#4J$!'B@,!#4/$i!#4/'i!#4/'^Q14Q!#N^$!#_l'E=!#l~'!#4/&!sG$!#8-$!#NB%!#4;3E!'@i+p+01[!|=0!+s~CSF`Q!#m=-!#4/8XO3SF!$%4$QFa!#4/'!/Ba1L!s[6!#Pa$QFcQ!x%'!$GG3!#3I2!s^$!#O&%Fe!#4/6m!#4/=Y!#4/-kO!#4//!$GX3j!#4/?!0J%%!#4/0!+tU%F!$GX@!+rw,SF!$GXJc!#4/6o!tC$p!#49~!#493OKSFi!#4/<h!v61F!$Gj@!v%$SF!$GjGkO3SF!s'$!$Gj0F!$Gj'FmQDoO2!s$SQDmQE;g02K;SFn!xo,l!xo$SFo!s9-!tW+!&Aj520!#4~/20!#4~,!#P]1t!sU-d!s5,!z[,lO2SFr!sb%!&5m-!#4~-!sg-!s5'!#4~'!#Pb,!#4Y$o!#4Y'!+c<%FuO2SFv!sN3n!sN+n!u3+!&sQ/!tl&Q!#5A$!#Pk,!#4~$k!#4~'k!#4~'yQ14Q!#Pk$!#\d'E`!#n2'!#4~&zQ14Q!#{T$!#PR%!#523!#PI$!wU+]!}40^!#4~D!tR$C!'Y[<p+!$[C$F!-Vd%F!-Vd&SF!$UX1L!s[6!'0]$QF~Q!x%&G0!s['!#4~:ZO3SG!yL&G1!#4~6o!#4~=[!#4~-mO!#4~-G!$al&Fo!#4q:!+m%1!vc$20!#4q$G3!#4q?m!#4q,G!uU$!#4qEe!#4q5!yK$2!sz$!#4{~!#4{0OKSG5!#4q<!+zp1G3!#4q?!v%$SG6!#4qFmO3SG7O3SG!#t}$!#4q&G!+cG&SG9QE9O2!s$SQFop,8strerrorp,2DKO!tH,,9vsnprintff0!s>$g02KWO1Q2z!sK'!1':&SG:g01S=SG;!zt,!#4~$3O1O2SG<!#58+3!#58%SG=O2SG!#PJ5!s['?!#5>+3!#5>-oO2SG@O2SGAO2SG!$pj:!sm'C!#5D+3!#5D%SGDO2SG!%p|22!}6$F!#3k$2!0T#$SGGO2SG!$BY22!t%$!%'o%2!uH'!wT$!$B73!t~$LQFuO2SG!$B73nO2SGN!#5V%!+e>$SGOO2SGPQ14Q!#Qx$!#_w-!s{%gO2SGQ!#5f%!+eQ$SGRO2SGSQ!#D8+9Q!#QM+!#5{,!so/aO2SGT!so&!,G;$SGUO2SG!#Gv$!#3Z&`!#66/!+f#DG!#kj$!#^X1!#661]O3SGXO2SGYQ1iQG!&[z$SGZO2SG!/o40!#6<2!sa$\O2SG]Q1dQG\Q!y&%^O2SG!#nf'!#6B:!sd$`O2SGa!tG$!%-V$SGbO2SGc!#6K-22!#6K%SGd!#6N6^!#6N,2!-\e$G!/Dd%SGfO2SGgQ!#DT1!+fk$SGhO1SGi!#3W8!+ft3!z~$!#6g%j!#6g>!tS$3SGk!tS'!'6b$!#6jDh!#6j64!tF$!u~$p!#6y~!#6y-OKSGmO5O4SGn!v<9!+tp$Go!#6p,j!#6p>!v2'p!v2'qQ!#6s>2!{#$rO3SG!'680G!'68'GtQE{O2SG!~4$vO2SGwO2SGxO2SGyO2SGzO2SG!sI$|O2SG}O2SG~O2SH0O2SH1O2SH2O2SH3O2SH4O2SH5O2SH6O2SH7O2SH8O2SH9O2SH:O2SH;O2SH<O2SH=QG;QG<QG=p!$Am+4SH>!s>$BQH<!s/$?QGAp!$az+4SH?!s>$EQH;!s/$CQGDp!%'5+4SH@!s>$HQH:!s/$FQG!sB$!~Q$BO4SHA!s>$KQH9!s/$IQGJf~f}O4SHB!s8$MQH8!s/$LQFufzfyO4SHC!s8$PQH7!s/$NQGOfvfuO4SHDQG;QFDQH6!s/$BQFCfrfqO4SHEQG;QExQH5!s/$vQEwfnfmO4SHF!sn$SQH4!s/$QQGRfjfiO4SHG!sS$_QH3!s/$]QE^fffeO4SHH!s8$9QH2!s/$7QE8fbfaO4SHI!s8$<QH1!s/$:QE;f^f]O4SHJQG;QDoQH0!s/$mQDnfZfYO4SHK!s8$rQG~!s/$pQDqfVfUO4SHL!tg$VQG}!s/$TQGUfRfQO4SHM!s8$WQG|fP!s^$2QG{!s/$0QD1fLfKO4SHN!sL$[QGz!s/$YQGZfHfGO4SHO!s8$_QGy!s/$]QG^fDfCO4SH!sw$GgQGx!s/$cQGf!s/$aQGbf<f;O4QGdf@f0O1QGef0i2;3H53pB212;i2<3H52pB012<O4SHQ!sb$lQGwQGif0f3O1g025=SHRg0277!}S9o!#4i6!0\g$!#4f?1O2O3f0O2!t\%!tU%SHS!tS$qQGvQGnf;!u1%pf0!sL%SHT!sO%!sL$sQGuf!z>%tQE{f!yk$EyQEzf4f3O4!s$%SHU!s1'!s$Gi2=3H51!t>$=i2>3H5!tK%>i2?3H48!tO$?QFp!#B-MG!|p%>QH=Q!}o/!}Z/!}E/!}0/!|y/!|j/!|[/!|L/!|=/!|-/!{w/!{h/!{Y/!{J/!{;/!{+:!zu/!zf/!zW/!ym2?!v-%k!x@'!xf'VQ!wmQ!wf%!w_%!wX%p+01QO6i2@3H49!s:$@i2A3H47!s3$Af0O5!sQ%i2B3H46!s3$B!s=+Ai2C3H44!s3$C!s=+Bi2D3H40!s3$Df2O5i2E3H4!sD%Ei2F3H4!|U%Ff3!s[&Ci2G3H33!s3$G!s[%H3H4!s7%H!sr&1!sT&F!sM/I3H41!s7$Ii2J3H3!z0%J!sT+D!sT/K3H3!uc%Ki2L3H3!uL%L!sT+J!sT/M3H3!v+%Mi2N3H3!sJ%N!sT+L!sT&!us'Ni2O2H!t]%O!sj%P3H3!vB%Pi2Q3H3!sD%Q!sj+G!sT/R3H3!v;%Ri2S3H2!t{%S!sT+Q!sT/T3H3!w/%Ti2U3H2!t{%U!sT+S!sT/V3H2!v;%Vi2W3H2!sJ%W!sT+U!sT/X3H2!v;%Xi2Y3H2!wR%Y!sT+W!sT/Z3H2!u\%Zi2[3H2!u\%[!sT+Y!sT/\3H2!u\%\i2]3H1!u\%]!sT+[!sT/^3H2!u\%^i2_3H1!u\%_!sT+]!sT/`3H1!u\%`i2a3H1!sJ%a!sT+_!sT/b3H1!u\%bi2c3H1!u\%c!sT+a!sT/d3H1!u\%di2e3H1!u\%e!sT+c!sT/f3H1!u\%fi2g2H!u[%g!sS+e!sS/h3H1!u[%hi2i2H!uZ%i!sS+g!sS/j2H!uY%ji2k2H!sH%k!sR+i!sR/l2H!uW%li2m2H!t_%m!sR+k!sR/n2H!uU%ni2o2H!v&%o!sR+m!sR&9O5i2p2H!t~%pi2q1!}Y%qp,6FK_rngO!08n$Q!s+$S!s+$!$g=$}fNO!%wv$}fM!s0%!0c3$!0br%}fG!sF+!1cD%!0-:%}!1fD'}!1hH'}f@!s0+?!s0+!1ko%!0`]$!0`&%}f;!s<&j!s+$l!s+$n!s+$p!s+$s!s+$u!s+$vQ1}fDO!0onU!&2n2!1>;RQ3qO4Q3qO5SHWO4SHXO1SH!&+-%H!%Y}&!t31tQ!sL%!/-K$QH!,,@%!0l&3!sw%[O2SH\!sl2!#Ur'!sq&!/po%H]!#d/%!vb%!0v33!sx%^!w@'!0nS3HW!0{M3H!-nN%H[!uB4!1$~5!t/%!%eN%H!$^s&!t<&!1$~2!t<-!1$~4!tY6!1$~2!t;%!%Z+%H!,Fr/!1$~4!t;1<!sC?=!sC?>!sC??!u:E@!u:7!#sD%Ha!u:/!#Ee$!wh6!#Eb'QH!#WaC!th'D!thE!#Wu,!0~|3!tu%bO3SH!-Y'$QHc!#f'&1!#X#9Q!sV%!-CJ$QHdQH!-uG7!#W&-!sY&!#u6%H!#u63QH!/4G:!1>=R!#Uu2!0MTNf;f:OKSHfO4QHfO5SHg!1%P=HgO4SH!-&C/Q!#Y:,!|g$!#vf9!1%P3!t7$!#KW1!~C5g!1%P&H!+cq<QHhO!%'O?!z#%!t`5W!t`CH!+cU<!tC5!#W[7!1%P3!zl$3SH!+ci2H!+ci'!1%P5!{I%O2!s$S!#=}$!#<f$!#<@$!#<R$!#<B$!#=2$!#>+$!#=j$!#>e$:i2r6g_str!#<d$ri2s5g_ms!#>G$si2t5g_err!s5$ti2u6g_see!#=f$ui2v6g_skip!s6$vi2w7g_reset!s7$wi2x:!t,$ategy!s:$xi2y7g_level!s7$yi2z6g_pas!s[%zi2{5g_eof!s5${i2|7g_star!sF%|i2}7g_again!s7$}i2~5g_how!s5$~i306g_jun!tt$30i318g_direc!sh$31i325g_ou!s5%2i334g_!st%33i346g_wan!sD%4i356g_siz!w%$35i36!t}$th!s6$6i374g_fd!s4$7i386g_mod!sT%8i393g_x!s3$9i3:!v^$l!uQ$3:!1+cJ!1@X'Hi3;1gn3000113;0101H113:13913813713613513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12rfPfLfHfDf@f<f8f4f3O9!1nGBQ1afUO5O4efTf0O!y~%qf0O1Q5aQ!1oL%GQ!1nZ6cQ!1Ye$2_Q!1Y=/2aQ!1X'UGf9O5SHkO4SHlO1SH!/-_%Hm!#@[:!sL$!/-V%Hn!#5]:!sw$oO2SHpO!#@[;!sq$!'G|%Hq!#@[A!sx$r!#@[<k!#@[4!%Hv%Ho!#@[G!t/$!&se%Hs!#@[Ak!#@[>k!#@[D!t;$!+Dg%Ht!#@[Ak!#@[>k!#@[>k!#@[>k!#@[>k!#@[D!u:$!,9I$QHu!#@[Dk!#@[/u!#@[Zk!#@[Q!tu$vO3SH!1sE%Hw!#@[D!sV$!+`6$QHxQ!{+1!#@[8!sY$!+Hi%H!+Hi3QHr!#@[[Gf:O5SHz!#?^>zO4SH{O!#?^;o!#?^Mz!#?^Fz!#?^'|!#?^=!+\pA!y&%!#?^D!t`4H|!#?^={!#?^Xk!#?^$!${\2H}!#?^>k!#?^X!1WZ$!1WS$!1WL$!1WF$!1W>$!1W6$!1W/$!1W$$!1Vz,Q!1Vu&Q!1Vc&Q!1V^XQ2{Q2|Q2~Q3CQ3DQ3EQ3FQ3GQ3HQ3IQ3LQ3M!1,j%!#V,7!/ca-!#U}-!/z'$!0T4%`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#Ua,!16L$!#U]:!#xYAQ1G!#TK%~O4SI0Q!11`'I1!sk$!#V>'!}x$3!-o`$SI!}i$1!'u:$SI3O2SI4!x1E!s$3!115+3xQ!0|A~!0|AoQ1G!0|B314Q!1#d$4HQ!v$YxQ!0r$$4YQ!0qb$!0qW$!0q4$!0pd$!/HW-!0p3$!0or$!0o`-!0oGF!0o-$!0nS-!0n#$!0mS$!0lS$!0kFG!v$$!+^<$!0j%-!0ia$4r!v$Y4YQ!0i?$4uQ!0^M$!0^&~!0^&iQ1G!0^'314Q!0aU$5?!v$ZuQ!0TR$5OQ!0T4$!0Si$!0S^$!0S6$!/,B-!0R]$!0RD4!0R2L!0QW-!0Q'$!0PW$!0OT$!0NDG!v$$!0M[$!0M#-!0L_$5h!v$Y5OQ!0L=$5jQ!0As$!0AP$!0A,~!0A,cQ1G!0A-314Q!0Dy$64!v$ZjQ!08@$6DQ!07u$!07R$!07/$!06|$!-jV-!06K$!0624!05xL!05E-!04q$!04E$!03E$!028G!v$$!01O$!00s-!00S$6[!v$Y6DQ!001$6]Q!/~?$!/}t$!/}Q$!/}%~!/}%]!v$$!/}&114Q!0%C$6u!v$Z]Q!/t`$75Q!/tL$!/t%$!/s^$!/s6$!-Oc-!/rR$!/r94!/r#L!/qL-!/px$!/pL$!/oL$!/n?GQ1GQ!/mV%!/lz-!/lZ$7M!v$Y75Q!/l=$7OQ!/bv$!/bS$!/b0$!/a`$!/aG~!/aGW!v$$!/aH114Q!/ex$7e!v$ZOQ!/Y-$7uQ!/Xr$!/XO$!/X+$!/W\$!-7[/!xR$!/V_4!/VML!/Ur-!/UF$!/Tr$!/Sr$!/ReGQ1GQ!/Q|%!/QH-!/Q$$8>!v$Z!/Pm&8@Q!/Gh$!/GE$!/Fz$!/FR$!-,J-!/Er~!/ErK!v$$!/Es114Q!/Jh$8T!v$Y8@Q!/=s$!/=i'!/=F$!/<{$!/<S$!,u4/!u\$!/;R4!/;@L!/:e-!/:9$!/9e$!/8e$!/7XG!v$$!'La$!/6;-!/5s$8|!v$Z!/5`&8}Q!/+x$!/+U$!/+2$!/'b$!,kD-!/&j~!/&jKQ1G!/&k314Q!//v$9A!v$Z}Q!-{1$9VQ!-zu$!-zR$!-z/$!-y_$!,[+/a!s+$!-x\3!-xJL!-wo-!-wC$!-vo$!-uo$!-tbG!v$$!-sy$!-sE-!-r}$9p!v$Y9VQ!-r`'!-jA$!-iv$!-iS$!-i'$!,QA-!-h9$!-gx~!-gxEQ1G!-gy314Q!-m=$:5!y&ZlQ!-`@1!-_u$!-_R$!-_&$!,AA/R!s+$!~P$!-]q-!-]_L!-]+-!-\X$!-\+$!-[+$!-YwG!v$$!-Y6$!-XZ-!-X:$:a!y&Z!-X#,!-Oh$!-OE$!-Nz$!-NR$!,7V/!uD$!-MG~!-MGE!v$$!-MH114Q!-Rb$:t!v$ZKQ!-Eo1!-EL$!-E%$!-DY$!+}0-!-Ca$!-CH4!-C6L!-B[-!-B/$!-A[$!-@[$!-?NGQ1GQ!->e%!->1-!-=i$;Q!v$Z!-=V&;RQ!-5G$!-4|$!-4Y$!-41$!+t`/p!s+$!-2x~!-2xD!v$$!-2y114Q!-8?$;d!v$Y;RQ!-'f'!-'\$!-'9$!-&n$!-&F$!+cD-!-%T$!-%;4!-%0L!-$U-!-$%$!-#U$!,~U$!,}HGQ1GQ!,|_%!,|'-!,{c$<B!v$Y:QQ!,{F'!,sQ$!,s-$!,rc$!,r;$!+Xu-!,qC$!,q&4!,pp~!,pp3!v$$!,pq114Q!,vG$<U!v$Z;Q!,if1!,iC$!,hx$!,hP$!+GC/u!s+$!,g?3!,g,L!,fR-!,e~$!,eR$!,dR$=!#<4J!,b\%!,b$-!,a`$=!#<4Y!,aM-!,Y`$!,Y=$!,Xr$!,XJ$!+<m-!,WX$!,W?4!,W,~!,W,3!v$$!,W-114Q!,\T$=G!v$Z|Q!,P/1!,O^$!,O5$!,N_$!+'$/!{l$!,MT4!,MBL!,Lg-!,L;$!,Kg$!,Jg$=!#iRJ!,Hh%!,H4-!,Gl$=!#iRY!,GY-!,?b$!,?9$!,>h$!,>:$!'xa-!,=<$!,<{4!,<i~!,<i3Q1G!,<j314Q!,BT$>!|+Z;=Q!,5N1!,4}$!,4T$!,3~$!'fW/!{l$!,2^4!,2LL!,1q-!,1E$!,0q$!,/k$!,-UG!v$$!+T&$!,+{-!,+X$>b!v$Z!,+E,!+|2$!+{a$!+{8$!+zb$!'UR/!ub$!+yB4!+y0~!+y03!v$$!+y1114Q!+~z$>!#E:Y<1Q!+qc1!+q:$!+pi$!+p;$!'J}-!+o:$!+ns4!+naL!+n--!+mZ$!+m-$!+l$$!+jgGQ1GQ!+i`%!+i%-!+h^$?P!v$Z!+hK,!+`4$!+_c$!+_:$!+^d$!'92/!x$$!+]D4!+]/~!+]/3!v$$!+]0114Q!+bz$?!|+Z<\Q!+U^1!+U5$!+Td$!+T6$!'-^-!+S5$!+Rn4!+RYL!+Q~-!+QR$!+P~$!+Ox$@!#x\J!+MI%!+Lj-!+LG$@!#x\Y!+L4-!+Cq$!+CH$!+Bw$!+BI$!&uU-!+AH$!+A%4!+@l~!+@l3!v$$!+@j114Q!+F]$@!#N@Y?CQ!+9R1!+9%$!+8X$!+8&$!&k-/!{~$!+6b4!+6ML!+5r-!+5F$!+4r$!+3l$@!#cNJ!+11%!+0R-!+0/$@!#cNY>>Q!+/j$@~Q!+#H$!'~w$!'~N$!'}x$!&ZV-!'|w$!'|X4!'|C~!'|C3Q!'|A514Q!+&2$A@!v$Y@~Q!'uU'!'nC$!'mr$!'mI$!'ls$!&Oq/!y&$!'kS4!'k>L!'j]e!v$$!'j[114Q!'q'$Ac!y&Z=Q!'cn1!'cE$!'bt$!'bF$!&@z-!'aE$!'`~4!'`iL!'`0-!'_Y$!'_&$!']y$B!y&K!'[+%!'ZM-!'Z&$B!y&Z!'Yo'BBQ!'Q{$!'QR$!'Q%$!'PS$!&70-!'OR$!'O34!'NvL!'N=e!v$$!'N;114Q!'Ta$B!#60YBBQ!'Gy$BgQ!'GO$!'F~$!'FU$!'F#$!&%&/!{B$!'D_4!'DJL!'Ci-!'C^$!'C/$!'A~$!'@eG!v$$!'?1$!'>R-!'>/$B~!v$ZgQ!'=X$C3Q!'6F$!'5u$!'5L$!'4v$!%x<-!'3u$!'3V4!'3AL!'2`-!'21YQ1G!'2/314Q!'9&$C!#{^YC3Q!'+I$CUQ!''w$!''N$!'&}$!'&O$!%mH/!{B$!'%/4!'$rL!'$9-!'#b$!'#W$!&~K$!&}2G!v$$!%Z|$!&zw-!&zT$Cm!v$ZUQ!&y}$CpQ!&sZ$!&s1$!&rS$!&q}$!%cA-!&pv$!&pW4!&pBL!&oa-!&o2$!&n[S!v$$!&nY114Q!&v<$Cx!v$ZpQ!&j/$DCQ!&ho$!&hF$!&gh$!&g:$!%XC/!{6$!&er4!&e]L!&d|-!&dM$!&cv$!&ck$!&bRGQ1GQ!&`v%!&`?-!&_t$D\!v$YDCQ!&^r$DbQ!&Yt$!&YK$!&Xz$!&XL$!%[Q/t!s+$!&V{3!&VfL!&V,-!&UV$!&U#$!&SvM!v$$!&St114Q!&\T$Dg!v$ZbQ!&Pa$E1Q!&P7$!&Of$!&O0$!&NZ$!%Ob-!&MP$!&M14!&LtL!&L;-!&Kd$!&K5$!&J9$!&HxGQ1GQ!&GD%!&FS-!&F0$EN!v$YE1Q!&Ej$ESQ!&B'$!&AZ$!&@|$!&@N$!&@/$!%Rp%a!s+$!&?'3!&>nL!&>5-!&=^$!&=/$!&;j$!&:^G!v$$!&:\114Q!&D^$EV!v$ZSQ!&:%$EoQ!&9@$!&8o$!&89$!&7c$!%VE$!%e+%!xL$!&6=4!&6$L!&5G-!&4p$!&4A$!&2|$!&1cGQ1GQ!&0/%!&/>114QE!$+dYEoQ!&-q$!&-I'!&,x$!&,B$!&+l$!%YM$!&'}$!&'h$!&'I4!&'4L!&&S-!&%|$!&%M$!&$0$!%~oG!v$$!%};$!%|J-!%|<'!v$X!%|<4!%{k$!%{5$!%z_$!%z@$!%yv$!%ya$!%yB4!%y,L!%xL-!%wu$!%wF$!%v%$F!#?6J!%s4%!%rC-!%qx$F!#?6YDmQE;QFnQFoQ!%q>$!%pm$!%p7$!%oa$!%o?$!%nx$!%nc$!%nD4!%n/L!%mN-!%lw$!%lH$!%k'$!%iwGQ1GQ!%hC%!%gR-!%g/$G9!y&Zo!%KlV14Q!%e?$!%dc$!%d>$!%cq$!%cY$!%c44!%bgF!%bB$!%aa-!%a+$!%`O$!%^x$!%]VG!vI$!%[z$I5Q!%[-'I6!sh$!xS$G!#iy$SI7O2SI8O2SI9O2SI:O2SI;O2SI<O2SI=O2SI>O2SI?O2SI@O2SIAO2SIBO2SICO2SIDO2SIEO2SIFO2SIGO2SIHO2SIIO2SIJO2SIKO2SILO2SIMO2SIN!%OJ+IM!%OJ+IL!%OJ+IK!%OJ+IJ!%OJ+II!%OJ+IH!%OJ+IG!%OJ+IF!%OJ+IE!%OJ+ID!%OJ+IC!%OJ+IB!%OJ+IA!%OJ+I@!%OJ+I?!%OJ+I>!%OJ'I=!%OJ+I<!%OJ+I;!%OJ+I:!%OJ+I9Q!%Tp$I6QI8QI5Q!%T_&SI!sb%sQI7!%Tb'I4!%Tb$I2QI3g01XMSIPp,5gfuel!$s<$1Gg01T?!s;,O2SIQg01YTSIRQ1nQ2!xF$S!$iF&nO2SIT!$t\&!2lr%1!2UV$!y>'U!s/'V!sN&!s\%Wg01Z<SIXg01ZXSIY!t,%f1O3pB0000i3<2HapB013<SIZQIWQIX!t9'!t-+pB1!sF$[Q!to&!y:$\Q!td,J!td,!0qW'SI]!s/'^!t#&!tO&J!tO,!tI'_!tI1K!tI3`!tI&1!3^f$qO1O1SIaO2SIb!tV,Ia!tV+!3e?$!sH%c!ta,!#FB%SIe!ta0Ia!ta5f!ta0!sk,!ta'g!ta'rO2SIh!tT,1rO2QI!%xz&Ii!s/'j!tA01r!tA5k!tA01s!tA3lf1g01VaSImg01[<g01[b!x]'O2QITeSInO1SIoQIif4Q!s3%pQIdf7!s3&qQI]f:!s3&rQIUg01d1SIsg01\cSIt!#6N$ItO1g01eMSIuQ1!3b@$ekSIv!s3'jcSIwg01fmSIx!s;'gXSIyg01h7SIzQIzg01hWSI{g01kGSI|!3L{$3P!s-%2O!3f~$m_SI}Q12!u=$g0232!xP%3SI~O2g01nbSJ0Q!sJ&GO2SJ1O4g01nBSJ2O7g01oIQ!tT&QI{O2SJ3g01okf0f2QImQ1@Q!,h+$5Q1@g020]f0f2O2Q1CO3dg021I!t&%f1O3O4SJ4i3=4__ffpB213=i3>8__varmap!s8$>i3?5__wit!s5$?QI2f0i3@7__arith!s<$@SJ5i3A7__sat59!s:$Ai3B!s7&7!s7$Bi3C!s7&5!s7$Ci3D!s7&3!s7$Di3E!s7&2!s7$E!s='F!s=&4!s7$F!se'G!s=&6!s7$G!t5'H!s=&8!s7$H!t]'I4cstr!s4$IQI2eQ!#4`/IQQISQIVQIZQI[QI\QI^QI_QI`QIbQIeQIfQIgQIhQIjQIkQIlQ!z;$Q!z4$Q!z,$Q!y~$QIsQ!yt/Q!yo&Q!yj&QIw!x2,yQ!yV$QI{Q!yL$QJ1g021hQI~O4QJ2O7QJ3QJ!uo%=!s+$>!s+$?QI3!%_q$3@SJ!ux%A!ux%!v=%!vZ%!s+$E!s2-F!sD-G!sV-H!sh-IQI3e!%`XD!s$5p!%`j3!%eDY!#<x~!#<x~!#<xiVQ!#<x+!#<lBQGh!%{K+3Q2QO3SJ7!{C{p-0!%&n$g01\CQItg01]Og01^;SJ8!s>%^dSJ9!s1%_MSJ:QJ:g01_lSJ;!3rK$Q!sP'bI!s-%c!sx&cSQ1!0?a$!sg$QJ:Q!sZ$2O3!s8';O2O3O3g01a]O2!|z'O3!#7r,dQSJ<!sS$!s+$!}5&f!s6&g01doSJ=Q12f1O2f2Q!s2%2O2O4O4f!sW+O4Q!#8T+fISJ>!}m9!~+>g01l2SJ?!vQ$lQ!3CT%J@g01lUSJAQJ1!~D&g00lfSJBQIzO1Q!t9VQJ@QJAQ!t:+1p!t:%C!#3M'!t&^!#:0$2!w_$0Q!sz4g01j?!se7f4O6O8O8O8!#4t:i3J4__x1pB013Ji3K4__x2!s4$Ki3L4__p!sB%LSJD!z;+!{W%f0Q1!3HH'f1!4_E$dQ21f3O2f5!#?9'!s+/13J!s+$K!s+$LSJEf0QHRp+02>p+02?f?fBp+01GO!#6R$@!#5n,!#6XfHR!%ND$HQ2PQJ7O1SJFeQJFfAf0O!%tk$<QGeQ!&-A5_!&-A-1!#A?$!#:ayJDQ!v8-?p+02@f@fCp+01H!v8'i3M!#<X$6!#9~$M!ue-G!v1-!v=MM!vC2<!v2,!s6$GQGie!%t;'!s?%SJG!%<C%!&,>-!%zl$2!%zlC1oO2O3SJHQGk!vl}5!v>rI2!v>4QJGQ!u<~IUQ!#?K%!u<n3!u<4O4!s$Up!%yG:!s3$@!s+$!%y9,!s+$!%y2,!s+$!%y',!s+$Df2!s6&E!s+$!%xn,!zG%!sF+!%x`=!s0$I!s+$!%xR7!s0$K!s+$!%xD7!s0$M!s+$!%x6=!s+$O!sV+P!s+$!%wz7!s0$R!s+$!%wl7!s0$!#UL$!%w^7!s0$V!s+$!%wP7!s0$X!s+$!%wB7!s0$Z!s+$!%w47!s0$\!s+$!%v~7!s0$^!s+$!%vp7!s0$`!s+$!%vb7!s0$b!s+$!%vT7!s0$d!s+$!%vF7!s0$!%\_$!%v97!s0$h!s+$!%v+7!s0$j!s+$!%ux7!s0$!%^-$!%ul7!s0$!%]e$!%u`7!s0$!%_L$!%uU~!%uU~Q14Q!%F=2}Q1G!%uVwH~O4SJIO1SJ!#Zv%JJ!%[O9!sL%!,PM$QJK!%QN:!sw$LO2SJM!sl2!%[O+!sq%!,8P%JN!%[OA!sx$O!vo'!%[O4~!%Uv3J!+:l%JL!%[OG!t/$!3'9$QJP!%[OA~!%[O>~!%[OD!t;$!'er%JQ!%[OA~!%[O>~!%[O>~!%[O>~!%[O>~!%[OD!u:$!-8B%JR!%[OD~!%[O-JR!%[OZ~!%[OQ!tu$SO3SJ!/7~%J!/7~CQ!sV%!/8#%JUQ!{+1!%[O7!sY%!/,G%J!/,G3QJO!%[O\!%t0$JW!%[P=JWO4SJ!2M3/Q1!%[P,JL!%[PL!t7$!uf$!%[P=JW!%[P&J!/9A<QJX!%Z30I0!%[>E!tN5J!/8h<!t14!%[>J~O4O3SJ!/8|2JZ!%[>>~O!%sv~!%sv2!s+$!%sT$s!s+$!%r2$u!s+$!4\x$!%q|$x!s+$!%s9$z!s+${!s+$|!s+$}!s+$~pB01!&9Q$!&:N$!&:3$!&=7$!&:m$!&;R$!&<-$!&;k$!&<h$!&<M$!%q8V!%q3~!%q3SG!%q39n20!yi+11!u#$!yb$!4aLARf!$%5$G;!{:&!|131^O!51C,_!s+$:!sI7!4zW3!s>,=!s>:>Q1!&1Y&?!sF1!t<%!3yI:1^!#6=$!4g:>!sK$SJ!4g;/J!4g;3!sq%!5&g1SJ\O2fO!v2$_QJ\f0!s1$!5#W1T!uk8fTO4SJ]!um6!s@%!+FR$>!3Cr$!4or1TO3SJ_!up?fT!uo+SJ`!4O~<!t9$a!uq0a!4O~3T!3zg%JbO2SJcO2SJdO2SJeO2SJfO2fGQG;QJ]QJffC!s1$^QJef?!v'$!u8%Jdf;!s@$_QJcf7!s1$`QJbf3f2!#O?2i3N4Hok'pB213Ni3O2H!~\$3O!{'$!#3^%!}$$2!{3-12!s/&!{Q%!s+$4!sLH5!sLH6!sLH7!sLH8!sL+1!sL>9!sLH:!sLH!#5`$;o").
Qed.

Lemma obound_again : forall (g : G) v, obound (set_again v g) = obound g.
Proof. intros g v. reflexivity. Qed.

Lemma comp_keep_again : forall (g g' : G) v, comp_keep g g' -> comp_keep g (set_again v g').
Proof. intros g g' v H. exact H. Qed.

Lemma hblk_set_again : forall (g : G) v, hblk (Some (set_again v g)) = hblk (Some g).
Proof. intros g v. apply hblk_same. repeat split. Qed.

Lemma flen_nn : forall s fd, 0 <= flen s fd.
Proof.
  ltac2:(KReplay.run1z (kr_t_MWCompTop ()) [] "##B]p%1p'2g02M5g004mS10g02NSf1f0O2g00iLS11g02OoS12O1Q11Q12g00LgS13g006hS14!s<%Q10f0!s-,4!s%$1g00;9S15g02PgS16g0232S17g00@0S18Q!s%$g00@US19O1O1O1S1:!s,%;O1S1<Q!tc$QJS1=g02R?S1>f6O1f1O2g01T?S1?g00N>S1@Q1;f0O2S1AO1S1BQ14i201xi214datan10112000021012100S1CQ1C!t|'!s%9i221fi234chani241pi256offseti262ski272idi286writeri292rdi2:2wri2;4sidei2<2sti2=3ctxi2>6familyi2?2afn01122000>1012320124125!s-;0010126201271282012912:003!s8%;12<1012=1012>!sM&?Q14!uw/!t@%O2!w{&2Q13!uf$!x/2Q!wG$Q1=Q1>f7!w=%Q!vy$!vl7DQ1D!vlA!ua~!ua,!uL%6Q17Q!yy'Q!yk%!yx'Eg01XMS1Fp,5gfuelO1!uw'?!s9,O2S1Gg01YTg00?RS1H!sp$!zf$S1IQ!s6$g0117S1JQ!s%,9!t9,O1S1KO2S1Lg00MCS1M!t3$IO2S1N!tA'KO2Q!s?$g010ZQ1I!s9$S1OO2pB1000S1P!s/'Q!s['!si$Rg01Z<S1Sg01ZX!s`%f1O3pB0000i2@2HapB012@S1TQ1RQ1S!sf'!t'+pB1!sF$Uf1g01VaS1Vg01[<g01[b!t9'O2Q1NeO1S1WQ1Pg01d1S1Xg01\cS1YO1Q15Q1YO1g01eMQ10!s0%kS1Z!s3'jcS1[g01fmS1\!s;'gXS1]g01h7S1^Q1^g01hWS1_g01kGS1`!~[$1m_!zB$4O2S1ag01nbS1bQ1aO4g01nBS1cO7g01oIQ!t$&Q1_O2S1dg01okf0f2Q1Vg00[lS1eg00_IS1fO2g004SQ1eg020]f0f!u[$fO3dg021I!tA%f1O3O4S1gi2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$C!w+'4O2f0i2D7__arith!sD$Di2E6__sat4!s6$Ei2F!s6%3!s6$F!s<'G4cstr!s4$GS1hi2H2ch!x>$Hf!v_$2S]S1iQ1EQ1hi2I3off!sE$I!s+$4!#7o$S1jQ!sK&!}}$8!}}'1Q1<!#7|%<!u#'!~P&f0!~D;!|k%<Q1FQ1A!|E,BO2Q!|]1GQ1LQ1QQ1TQ1UQ!yN$!vr$XQ!yG2doQ10!t`%!yD+f!x:-]Q!y2$Q1_Q1[!s=9`!t$$aQ1bg01l2!s4$9O2O4Q1cO7S1kg00lfQ1^O1Q1kO8Q1dQ1g!x:%!x-%!w}%i2J4__x1!v]$J!sm$3Q14f0O!#5w%f1!|E0Jf0Q1?Q!#9q$6O2O1f5O2!xS%!x3%!x?1K5cstr0!s5$K!xF%i2L1l!t>$Lf!uN$hi2M1o!w?%M!#7R&L01!sU$M!xM7lQ1lQ1jQ1hg02TMQ1!y:%6!sv%EQ1e!s|$N2pw!s?$Ni2O2pi!s2$O!sk%!sJ$e!s`':!s+$9!sA'h!sk%g02UG!sp$P3st_!sJ$Pi2Q3ss!s3%Qi2R3si!s3%Rf2!sf$3g02VA!s]$S4ctx!sD%S!tj%0!s>$T4fam!s>%T!u&&g02W<!sC$U3af!sB%Ui2V3a!t,&V!tk%!#9F%10>1112321!#96%!s-:011112621!#9F%1!#9F%131!#9F+112=1112>!sM&?i2W1e!tD$W!wi&!wd'1!#<8&!wd&!y;%g02X5!tn%O2ei2X2fd!se$Xi2Y1s!s1$Yo").
Qed.

(** gz_init when nothing is allocated yet (gz_zero, gz_write and gzprintf start with it, as gz_comp does): the
    facts kept, the bound not raised, the ghost's fd facts kept; -1 only from its allocation failure, with no input
    pending. *)
Definition init_post (Y : list bptr) (g : G) (s0 : GSt) (p : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p) /\ comp_keep g (fst p) /\ obound (fst p) <= obound g
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g)
  /\ (snd p = 0 \/ snd p = -1)
  /\ (snd p = 0 -> g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = s_ain (g_strm g))
  /\ (snd p = -1 -> s_ain (g_strm (fst p)) = 0) /\ s_src (g_strm (fst p)) = s_src (g_strm g)
  /\ wmove (g_fd g) s0 s.

Lemma mw_init_step : forall Y (g : G) s0,
  wc_ok g -> wr_roomb s0 (g_fd g) 0 = true ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo)
        (if g_size g =? 0 then gz_init gops g else gret gops (g, 0)) (init_post Y g s0).
Proof.
  intros Y g s0 Hw H0.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  set (R0 := fun s => wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g)
                      /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
  assert (HR0 : ghost_only R0) by (intros s p H; exact H).
  destruct (Z.eqb_spec (g_size g) 0) as [Es|Ns].
  - destruct (proj1 Hfr Es) as [Ha0 Ez0].
    eapply mspec_conseq.
    { apply (mw_gz_init dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
               i_reset i_end Pinit DINIT Y g R0 HR0 Es Ez0 (fun E => proj1 (proj2 Hfr E)) Hmsg ltac:(lia)). }
    + intros s mo [-> Ho]. split; [exact Ho | split; [exact H0 | split; [reflexivity | split; reflexivity]]].
    + intros [g0 r0] s mo [[Ho Hcase] (Hr & Hl & Hfds & Hfs)]. unfold init_post. cbn [fst snd] in *.
      assert (Hm0 : wmove (g_fd g) s0 s) by (apply wmove_same; assumption).
      destruct Hcase as [[Er Hf]|[[Er [Hd Hc]]|[Er [Hd Hc]]]].
      * destruct (wc_init_fail g g0 Hw Es Hf) as (Hw' & Hob & Hk & Ha' & Hst').
        split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [lia|]. split; [exact Hr|].
        split; [exact Hl|]. split; [right; exact Er|].
        split; [intros E; rewrite Er in E; discriminate|]. split; [intros _; exact Ha'|].
        split; [rewrite Hst'; reflexivity | exact Hm0].
      * destruct (wc_init_comp g g0 Hw Es Hd Hc) as (Hw' & Hob & Hk & Ha' & Hs' & _).
        split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [exact Hob|]. split; [exact Hr|].
        split; [exact Hl|]. split; [left; exact Er|].
        split; [intros _; split; [exact Hs' | rewrite Ha', Ha0; reflexivity]|].
        split; [intros E; rewrite Er in E; discriminate|]. split; [|exact Hm0].
        destruct Hc as (pi & inb & po & outb & d & _ & _ & _ & ->). reflexivity.
      * destruct (wc_init_dir g g0 Hw Es Hd Hc) as (Hw' & Hob & Hk & Ha' & Hs' & _).
        split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [lia|]. split; [exact Hr|].
        split; [exact Hl|]. split; [left; exact Er|].
        split; [intros _; split; [exact Hs' | rewrite Ha', Ha0; reflexivity]|].
        split; [intros E; rewrite Er in E; discriminate|]. split; [|exact Hm0].
        destruct Hc as (pi & inb & _ & ->). reflexivity.
  - apply mspec_ret. intros s mo [-> Ho]. unfold init_post. cbn [fst snd].
    split; [exact Ho|]. split; [exact Hw|]. split; [apply comp_keep_refl|]. split; [lia|]. split; [exact H0|].
    split; [reflexivity|]. split; [left; reflexivity|].
    split; [intros _; split; [exact Ns | reflexivity]|]. split; [intros E; discriminate E|].
    split; [reflexivity | apply wmove_refl].
Qed.

(** gz_comp's post (from the state [s0] it starts in). *)
Definition comp_post (Y : list bptr) (g : G) (s0 : GSt) (C : Z) (r : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ comp_keep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ (snd r = 0 \/ snd r = -1) /\ s_ain (g_strm (fst r)) = 0 /\ (snd r = -1 -> g_size g = 0)
  /\ s_src (g_strm (fst r)) = src_adv (s_src (g_strm g)) (s_ain (g_strm g)) /\ wmove (g_fd g) s0 s.

Lemma comp_keep_reset : forall (g : G) v, comp_keep g (set_reset v g).
Proof. intros g v. repeat split; auto. Qed.

Lemma hblk_set_reset : forall (g : G) v, hblk (Some (set_reset v g)) = hblk (Some g).
Proof. intros g v. apply hblk_same. repeat split. Qed.


(** gz_comp's deflate loop and its Z_FINISH, from a live compressing handle. *)
Lemma mw_comp_tail : forall Y (g g1 : G) d1 s0 s1 mo1 C flush,
  comp_keep g g1 -> wc_ok g1 -> g_size g1 <> 0 -> g_direct g1 = 0 -> g_reset g1 = 0 -> s_z (g_strm g1) = ZDef d1 ->
  s_ain (g_strm g1) < 2 ^ 31 -> 0 <= flush <= Z_BLOCK ->
  own_g (hblk (Some g1) ++ Y) s1 mo1 -> g_fd g1 = g_fd g -> wr_roomb s1 (g_fd g) 0 = true ->
  wmove (g_fd g) s0 s1 -> s_src (g_strm g1) = s_src (g_strm g) -> s_ain (g_strm g1) = s_ain (g_strm g) ->
  flen s1 (g_fd g) + pend g1 + 3 * (dbud d1 + DK * s_ain (g_strm g1)) + 9 * fcost flush + DW * skp g1 + rsv flush
  <= C ->
  C - DW * skp g1 < WFILE_MAX ->   (* 1.4: the writes never spend the pending skip's zeros (gz_zero's rounds) *)
  mspec (fun s mo => s = s1 /\ mo = mo1)
    (gbind gops (gz_dloop gops gfuel gfuel g1 flush Z_OK)
       (fun x => match x with
                 | (g2, r2) => if r2 =? -1 then gret gops (g2, -1)
                               else gret gops (if flush =? Z_FINISH then set_reset 1 g2 else g2, 0)
                 end))
    (comp_post Y g s0 C).
Proof.
  intros Y g g1 d1 s0 s1 mo1 C flush Hk1 Hw1 Hs1 Hd1 Hr1 Ez1 Ha31 Hfl Ho1 Efd H01 Hm1 Hsrc1 Hain1 HC HW.
  pose proof Hw1 as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  destruct (Hz2 d1 Ez1) as (Hi1 & Hb1 & Hl1). specialize (Hl1 Hr1).
  pose proof (dl_of_wc g1 Hw1 Hs1 Hd1 Ha31) as Hdl.
  pose proof Hdl as (_ & _ & _ & _ & _ & (Ha0 & _) & _ & _).
  pose proof (flen_nn s1 (g_fd g)) as Hfl0.
  assert (Hpend : 0 <= pend g1) by (unfold pend; pose proof Hdl as (_ & _ & Hx & _); lia).
  pose proof (skp_nn g1 Hok) as Hsk.
  assert (HDW : 0 <= DW * skp g1) by nia.
  pose proof (Z.mul_nonneg_nonneg DK (s_ain (g_strm g1)) ltac:(lia) Ha0) as HKa.
  pose proof (dla_false_le FK FK_rng (s_aout (g_strm g1)) flush) as Hdla.
  pose proof (dla_nn FK FK_rng false (s_aout (g_strm g1)) flush) as Hdla0.
  pose proof (fcost_rng FK FK_rng flush) as Hfc.
  pose proof (rsv_nn flush) as Hrs.
  cbn [gbind gret gzops].
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_dloop dblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
               gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL gfuel (hblk (Some g1) ++ Y) g1 d1 s1
               (C - DW * skp g1 - rsv flush) flush Z_OK false Hdl Ez1 Hi1 Hb1 (or_introl Hl1) (or_introl Hl1) Hfl).
      + intros E. discriminate E.
      + unfold WFILE_MAX in HW. lia.
      + rewrite Efd. exact H01.
      + rewrite Efd. lia.
      + lia.
    - intros s mo [-> ->]. split; [reflexivity | exact Ho1]. }
  intros [g2 r2]. apply mspec_pointwise.
  intros s2 mo2 (Ho2 & Er & Hdl2 & Hk2 & Ha2 & Hsrc2 & (d' & Ez2 & Hi2 & Hdb2 & Hb2 & Hl2 & H02 & HC2) & Hm2).
  cbn [fst snd] in *. subst r2. change (0 =? -1) with false. cbv iota.
  rewrite Efd in H02, HC2, Hm2.
  assert (Hb12 : hblk (Some g2) = hblk (Some g1)).
  { apply hblk_same. destruct Hk2 as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16
                                      & K17 & K18 & K19 & K20 & K21 & K22 & K23).
    repeat split; try congruence. rewrite Ez1, Ez2. cbn. unfold MHandle.dblk in *. exact Hdb2. }
  assert (Hr2 : g_reset g2 = 0) by (destruct Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                     & E & _); rewrite E; exact Hr1).
  assert (Hsk2 : skp g2 = skp g1).
  { unfold skp. destruct Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K19 & K20 & _).
    rewrite K19, K20. reflexivity. }
  assert (Hd2 : g_direct g2 = 0) by (destruct Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K11 & _); rewrite K11;
                                     exact Hd1).
  assert (Hs2 : g_size g2 <> 0) by (destruct Hk2 as (_ & _ & _ & _ & _ & _ & K7 & _); rewrite K7; exact Hs1).
  assert (Hob2 : obound g2 <= pend g2 + 3 * dbud d' + DW * skp g1).
  { unfold obound, zbud, rbud. rewrite Hsk2, Hd2, Ha2, Ez2, Hr2.
    replace (g_size g2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs2). cbn. lia. }
  apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
  destruct (Z.eqb_spec flush Z_FINISH) as [Ef|Nf].
  - (* Z_FINISH: a new member next *)
    assert (Hw2 : wc_ok (set_reset 1 g2)).
    { apply (wc_after_loop (set_reset 1 g1) (set_reset 1 g2) d' (wc_set_reset1 g1 Hw1) Hs1 Hd1 Hdl2); auto.
      all: first [ cbn; intros E; discriminate E
                 | destruct Hk2 as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16
                                    & K17 & K18 & K19 & K20 & K21 & K22 & K23);
                   repeat split; auto; exact K23 ]. }
    split; [rewrite hblk_set_reset, Hb12; exact Ho2|]. split; [exact Hw2|].
    split; [exact (comp_keep_trans g g1 _ Hk1 (comp_keep_trans g1 g2 _ (comp_keep_dl g1 g2 Hk2)
                                                                 (comp_keep_reset g2 1)))|].
    split; [exact H02|].
    (* 1.4 (O2): the pending reset reserves the next member *)
    assert (Eob1 : obound (set_reset 1 g2) = obound g2 + 3 * HB0).
    { unfold obound, rbud, pend, zbud, skp. cbn [set_reset g_reset g_direct g_size g_strm g_x g_seek g_skip].
      rewrite Hr2, Hd2. cbn [Z.eqb]. lia. }
    assert (Ers : rsv flush = 3 * HB0) by (unfold rsv; rewrite Ef; reflexivity).
    split; [cbn [fst]; rewrite Eob1; lia|].
    split; [left; reflexivity|]. split; [exact Ha2|]. split; [intros E; discriminate E|].
    split; [|exact (wmove_trans _ _ _ _ Hm1 Hm2)].
    cbn [fst]. change (s_src (g_strm g2) = src_adv (s_src (g_strm g)) (s_ain (g_strm g))).
    rewrite Hsrc2, Hsrc1, Hain1. reflexivity.
  - (* otherwise: still live *)
    assert (Hw2 : wc_ok g2).
    { apply (wc_after_loop g1 g2 d' Hw1 Hs1 Hd1 Hdl2 Hk2 Ha2 Ez2 Hi2 Hb2). intros _. exact (Hl2 Nf Hl1). }
    split; [rewrite Hb12; exact Ho2|]. split; [exact Hw2|].
    split; [exact (comp_keep_trans g g1 g2 Hk1 (comp_keep_dl g1 g2 Hk2))|].
    split; [exact H02|]. split; [cbn [fst]; lia|].
    split; [left; reflexivity|]. split; [exact Ha2|]. split; [intros E; discriminate E|].
    split; [cbn [fst]; rewrite Hsrc2, Hsrc1, Hain1; reflexivity | exact (wmove_trans _ _ _ _ Hm1 Hm2)].
Qed.

(** gz_comp, with the file cap needed only below the pending skip's zeros (1.4: gz_zero's rounds hand gz_comp
    their zeros while the skip still counts them; gz_comp never writes the skip's budget). *)
Lemma mw_gz_comp_sk : forall Y (g : G) s0 C flush,
  wc_ok g -> 0 <= flush <= Z_BLOCK -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + 9 * fcost flush + rsv flush <= C ->
  C - DW * skp g < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_comp gops gfuel g flush) (comp_post Y g s0 C).
Proof.
  intros Y g s0 C flush Hw Hfl Ha31 H0 HC HW.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (flen_nn s0 (g_fd g)) as Hfl0.
  pose proof (fcost_rng FK FK_rng flush) as Hfc.
  pose proof (rsv_nn flush) as Hrs.
  unfold gz_comp. cbn [gbind gret gunr gzops gd_reset].
  set (R0 := fun s => wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g)
                      /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
  assert (HR0 : ghost_only R0) by (intros s p H; exact H).
  eapply mspec_bind with (Q1 := fun p s mo =>
      (snd p = -1 /\ comp_post Y g s0 C p s mo)
      \/ (snd p = 0 /\ own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p) /\ comp_keep g (fst p)
          /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = s_ain (g_strm g)
          /\ obound (fst p) <= obound g /\ R0 s /\ s_src (g_strm (fst p)) = s_src (g_strm g))).
  { destruct (Z.eqb_spec (g_size g) 0) as [Es|Ns].
    - destruct (proj1 Hfr Es) as [Ha0 Ez0].
      eapply mspec_conseq.
      { apply (mw_gz_init dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                 i_reset i_end Pinit DINIT Y g R0 HR0 Es Ez0 (fun E => proj1 (proj2 Hfr E)) Hmsg ltac:(lia)). }
      + intros s mo [-> Ho]. split; [exact Ho | split; [exact H0 | split; [reflexivity | split; reflexivity]]].
      + intros [g0 r0] s mo [[Ho Hcase] (Hr & Hl & Hfds & Hfs)]. cbn [fst snd] in *.
        destruct Hcase as [[Er Hf]|[[Er [Hd Hc]]|[Er [Hd Hc]]]].
        * left. split; [exact Er|].
          destruct (wc_init_fail g g0 Hw Es Hf) as (Hw' & Hob & Hk & Ha' & Hst').
          split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [exact Hr|].
          split; [rewrite Hl, Hob; lia|]. split; [right; exact Er|]. split; [exact Ha'|].
          split; [intros _; exact Es|].
          split; [cbn [fst]; rewrite Hst', Ha0, src_adv_0; reflexivity | apply wmove_same; assumption].
        * right. split; [exact Er|].
          destruct (wc_init_comp g g0 Hw Es Hd Hc) as (Hw' & Hob & Hk & Ha' & Hs' & _).
          split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [exact Hs'|].
          split; [rewrite Ha', Ha0; reflexivity|]. split; [exact Hob|].
          split; [split; [exact Hr | split; [exact Hl | split; [exact Hfds | exact Hfs]]]|].
          destruct Hc as (pi & inb & po & outb & d & _ & _ & _ & ->). reflexivity.
        * right. split; [exact Er|].
          destruct (wc_init_dir g g0 Hw Es Hd Hc) as (Hw' & Hob & Hk & Ha' & Hs' & _).
          split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [exact Hs'|].
          split; [rewrite Ha', Ha0; reflexivity|]. split; [lia|].
          split; [split; [exact Hr | split; [exact Hl | split; [exact Hfds | exact Hfs]]]|].
          destruct Hc as (pi & inb & _ & ->). reflexivity.
    - apply mspec_ret. intros s mo [-> Ho]. right. cbn [fst snd]. split; [reflexivity|].
      split; [exact Ho|]. split; [exact Hw|]. split; [apply comp_keep_refl|]. split; [exact Ns|].
      split; [reflexivity|]. split; [lia|].
      split; [split; [exact H0 | split; [reflexivity | split; reflexivity]] | reflexivity]. }
  intros [g0 r0]. apply mspec_pointwise. intros s1 mo1 Hcase.
  destruct Hcase as [[Er Hpost]|[Er (Ho1 & Hw0 & Hk0 & Hs0 & Ha0 & Hob0 & (Hr1 & Hl1 & Hfds1 & Hfs1) & Hsrc0)]];
    cbn [fst snd] in *; subst r0.
  { change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->]. exact Hpost. }
  change (0 =? -1) with false. cbv iota.
  assert (Hm01 : wmove (g_fd g) s0 s1) by (apply wmove_same; assumption).
  pose proof Hw0 as (Hm0 & Hok0 & Hfr0 & Hmsg0 & Hout0 & (Hz10 & Hz20) & Hsr0 & Hfd0 & Hsw0).
  assert (Efd : g_fd g0 = g_fd g) by (destruct Hk0 as (_ & _ & E & _); exact E).
  assert (Hsk : skp g0 = skp g)
    by (unfold skp; destruct Hk0 as (_ & _ & _ & _ & _ & _ & _ & _ & K9 & K10 & _); rewrite K9, K10; reflexivity).
  assert (HW0 : C - DW * skp g0 < WFILE_MAX) by (rewrite Hsk; exact HW).
  assert (Ha0n : 0 <= s_ain (g_strm g0)) by lia.
  assert (Hfl1 : flen s1 (g_fd g) + obound g0 + 9 * fcost flush + rsv flush <= C) by lia.
  pose proof (skp_nn g0 Hok0) as Hsk0.
  assert (HDW : 0 <= DW * skp g0) by nia.
  destruct (Z.eqb_spec (g_direct g0) 0) as [Hd|Hd].
  - (* compressing *)
    replace (negb (g_direct g0 =? 0)) with false by (rewrite Hd; reflexivity). cbv iota.
    assert (Hcl : comp_live g0) by (split; [exact Hs0 | split; [exact Hm0 | exact Hd]]).
    destruct (Hz10 Hcl) as [d Ez]. destruct (Hz20 d Ez) as (Hi & Hb & Hl).
    assert (Hob0' : obound g0
                    = pend g0 + 3 * dbud d + rbud g0 + DW * s_ain (g_strm g0) + DW * skp g0).
    { unfold obound, zbud. rewrite Hd, Ez. replace (g_size g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs0).
      reflexivity. }
    assert (Hpend0 : 0 <= pend g0) by (unfold pend; destruct (Hout0 Hcl) as (Hx & _); lia).
    pose proof (Z.mul_le_mono_nonneg_r (3 * DK) DW (s_ain (g_strm g0)) Ha0n ltac:(lia)) as HDK.
    destruct (Z.eqb_spec (g_reset g0) 0) as [Er0|Nr0].
    + (* no reset pending: the loop *)
      assert (Erb : rbud g0 = 0) by (unfold rbud; rewrite Er0; reflexivity).
      replace (negb (g_reset g0 =? 0)) with false by (rewrite Er0; reflexivity). cbv iota.
      apply mspec_bind_mret. cbv beta iota.
      apply (mw_comp_tail Y g g0 d s0 s1 mo1 C flush Hk0 Hw0 Hs0 Hd Er0 Ez ltac:(lia) Hfl Ho1 Efd Hr1 Hm01 Hsrc0
               Ha0).
      * lia.
      * exact HW0.
    + (* a reset pending (1.4, O2): nothing to do without input unless flushing, else a new member *)
      assert (Erb : rbud g0 = 3 * HB0)
        by (unfold rbud; replace (g_reset g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Nr0); reflexivity).
      replace (negb (g_reset g0 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Nr0). cbv iota.
      destruct ((s_ain (g_strm g0) =? 0) && (flush =? Z_NO_FLUSH)) eqn:Est.
      * apply andb_true_iff in Est. destruct Est as [Ea Ef]. apply Z.eqb_eq in Ea.
        apply mspec_bind_mret. cbv beta iota. apply mspec_ret. intros s mo [-> ->].
        split; [exact Ho1|]. split; [exact Hw0|]. split; [exact Hk0|]. split; [exact Hr1|]. split; [cbn [fst]; lia|].
        split; [left; reflexivity|]. split; [exact Ea|]. split; [intros E; discriminate E|].
        split; [cbn [fst]; rewrite Hsrc0, <- Ha0, Ea, src_adv_0; reflexivity | exact Hm01].
      * rewrite Ez. apply mspec_bind_mret. cbv beta iota.
        destruct (wc_reset_step g0 d Hw0 Ez) as (Hw1 & Hb1 & Hbr).
        apply (mw_comp_tail Y g (set_reset 0 (set_z (ZDef (d_reset d)) g0)) (d_reset d) s0 s1 mo1 C flush
                 (comp_keep_trans g g0 _ Hk0 ltac:(repeat split; auto)) Hw1 Hs0 Hd eq_refl eq_refl ltac:(cbn; lia) Hfl
                 ltac:(rewrite Hb1; exact Ho1) Efd Hr1 Hm01 Hsrc0 Ha0).
        -- assert (Hpp : pend (set_reset 0 (set_z (ZDef (d_reset d)) g0)) = pend g0) by reflexivity.
           assert (Hai : s_ain (g_strm (set_reset 0 (set_z (ZDef (d_reset d)) g0))) = s_ain (g_strm g0))
             by reflexivity.
           assert (Hsp : skp (set_reset 0 (set_z (ZDef (d_reset d)) g0)) = skp g0) by reflexivity.
           rewrite Hpp, Hai, Hsp. lia.
        -- change (skp (set_reset 0 (set_z (ZDef (d_reset d)) g0))) with (skp g0). exact HW0.
  - (* direct: write the pending input as it is *)
    replace (negb (g_direct g0 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hd). cbv iota.
    destruct (wc_direct_done g0 Hw0 Hd) as (Hw' & Hob' & Hk' & Hb').
    assert (Eob : obound g0 = s_ain (g_strm g0) + DW * skp g0)
      by (unfold obound; replace (g_direct g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hd); reflexivity).
    destruct (Z.eqb_spec (s_ain (g_strm g0)) 0) as [Ea|Na].
    + assert (Hgf : exists n, gfuel = S n) by (destruct gfuel as [|n]; [cbn in GFUEL; lia | exists n; reflexivity]).
      destruct Hgf as [n En]. rewrite En. cbn [gz_direct_loop]. rewrite Ea. cbn [Z.eqb].
      apply mspec_ret. intros s mo [-> ->].
      split; [exact Ho1|]. split; [exact Hw0|]. split; [exact Hk0|]. split; [exact Hr1|]. split; [cbn [fst]; lia|].
      split; [left; reflexivity|]. split; [exact Ea|]. split; [intros E; discriminate E|].
      split; [cbn [fst]; rewrite Hsrc0, <- Ha0, Ea, src_adv_0; reflexivity | exact Hm01].
    + eapply mspec_conseq.
      { apply (mw_direct_loop strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
                 gfuel (hblk (Some g0) ++ Y) g0 s1 (C - DW * skp g0)); cbv zeta.
        - exact Hfd0.
        - exact Ha0n.
        - unfold GZ_MAXPUT. lia.
        - exact (proj2 Hsr0 Na).
        - rewrite Efd. exact Hr1.
        - rewrite Efd. lia.
        - exact HW0. }
      * intros s mo [-> ->]. split; [reflexivity | exact Ho1].
      * intros r s mo (Ho & -> & Hr & Hl & Hmd). rewrite Efd in Hr, Hl, Hmd.
        cbn [fst]. rewrite mw_in_advance_again.
        split; [rewrite hblk_set_again, Hb'; exact Ho|]. split; [exact (wc_ok_again _ _ Hw' (wl_again_or _ _))|].
        split; [exact (comp_keep_again _ _ _ (comp_keep_trans g g0 _ Hk0 Hk'))|]. split; [exact Hr|].
        split; [rewrite obound_again, Hob'; lia|].
        split; [left; reflexivity|]. split; [cbn; lia|]. split; [intros E; discriminate E|].
        split; [|exact (wmove_trans _ _ _ _ Hm01 Hmd)].
        cbn [fst].
        change (src_adv (s_src (g_strm g0)) (s_ain (g_strm g0)) = src_adv (s_src (g_strm g)) (s_ain (g_strm g))).
        rewrite Hsrc0, Ha0. reflexivity.
Qed.

(** gz_comp under the whole cap (the 1.3.1 statement). *)
Lemma mw_gz_comp : forall Y (g : G) s0 C flush,
  wc_ok g -> 0 <= flush <= Z_BLOCK -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + 9 * fcost flush + rsv flush <= C ->
  C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_comp gops gfuel g flush) (comp_post Y g s0 C).
Proof.
  intros Y g s0 C flush Hw Hfl Ha31 H0 HC HW. apply mw_gz_comp_sk; try assumption.
  pose proof (skp_nn g (proj1 (proj2 Hw))). pose proof DW_ge. pose proof DK_pos. nia.
Qed.

End CompTop.
