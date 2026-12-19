(** * Bridge.Infl.IArmTypeKit — the shared kit of pairs I7 (TYPE, TYPEDO) and I8 (STORED,
    COPY_, COPY).

    [icore] carried across each move these arms make:
    - a bit-reader move: S5's [wbr w b'] against RT's [qset_br q b'] ([icore_wbr]), and the
      [IBits] macro equations restated against an [icore] hypothesis ([icore_needbits],
      [icore_dropbits], [icore_bytebits], [icore_initbits], [icore_bits], [icore_hold]);
    - a state write: S5's [iset_mode]/[iset_last]/[iset_length]/[fixedtables] against RT's
      [qmode]/[set_last]/[set_length]/[fixedtables] ([icore_mode], [icore_last],
      [icore_length], [icore_fixed]), all through [icore_st];
    - the per-trip outcomes ([step_leave_ok], [step_bad_ok], [step_cont_ok]) and the [imode]
      cases these arms end in. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require InflateState InflateArms.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base ZBitsIn Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelInfl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require S5IFields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.Infl Require Import IInv IBits.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_IArmTypeKit () := KReplay.lz_vm "#&_AI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit6Bridge8IRelInfl2IS=inflate_state00!t2uRI6IS!t'%C9!t'r<ist_core_relI47Corelib4Init5Logic3and!tGv7hdr_relC!vMv5s_hdr!u%uwin!u%~win!u%ucu!w+~_cu!w+vtab!u%~tab!u%ubld!u%~bldC;!t$i4Infl4IInv2IA;fixedtables!u1w!t-0!#3a68eq_ind_r!#4#+7Numbers7BinNums1Z00!tjk9S5IFields2IS6is_was!xzd1Z<I!#8O$State=iset_distcode!t+s<!t+$lenbits!t'|codeK!t'r7codeptr02K!xZ?!sD>8positive01!sKG!spH3!u]|3!#<:72eq!{5m!#?k-7is_m!z/v!{5,!z0$!#56vm_va!#68w6h!v1%!t%v<!v4~!v4$<!#3L/!#7Bv!#3O-!t-~codeK!xKwTblRef02!t'~03!}a{last!{Yz!t%y!u,%wrap!u,z!t%yIS;is_havedic!w8x:h!t,~IS8is_flag!}Zx7h!t&{!yE%dmax!yEz!t%y!w6%check!w6z!t&z!u/%tot!#<8x7h!t&{!y?%head!y?z!t%y!w6%w!#<'z7w!t&{!u/&size!u/{!t&y!u/&hav!u/|!t&y!u/&next!u/{!t&$!#`I7iff!s?9not!#Kg19Datatypes6option!#a&e1Z5ZProg3bl!#5Kw=is_window_blkK!uGC2!ui<4bool!#NXv!wg$allocK!tJA1!w3f6ZIface7arr_len!w8w9!w8+C56Stdlib6ZArith6BinInt1Z6shiftl!sF<2le!#_gj7IRelArr!uh$!#_fzw_win!#W[?1!w0{length!uLw8u!t'|!u1%offset!u1z!t'{!#7R$extra!~ixu!t&{!#A}$back!#3Mmswrap32!v$w6u!t{%!}fwu!#fUg!t$3;!#`g%!#3mxIS:!~M%!#[5z9t!t+}!#Sk$!#]C~:!#^J~!wB+!#IDz9!#_O}!wB,!u4{:!#co~!#4f$!#GBz6t!t%z!#U~%ode!#3ot6ENOUGH!#AYstbl!#AYz7t!v&&!y6zsane!y6z!t%y!y6%!#7s{7b!t&{!}F&!#J[wRI6b!t%z!w6&di!#jtx7b!t&{!#^=%!#W{y6b!t%z!#o'%en!#5Ut5NLENS!v+z!u$$!v+zwork!v+vWORK!u%k!$-~/!#JO'!t'{sane!#KTl3arr!tyx!#=`+!v#{!y0$!t'{!{9o!t'4!#Atn!t'4!#4In!x@4!#7Vo!v65!#:dm!u15!#=qn!t+0!#LV,I!v9x!$4k&!$<`x!#Ptv!v>7!t-|!#\Ks!t+0!#_\t!t,4!#aip!t,0!#l90!u8|!#i2%!xL{w!#60{!#uTs!t+5!#w_n!t+5!#V?n!#773!#}|n!u14!$%1o!t+4!$+@o!v74!$/Nn!u14!$2[o!#893!$5mr!v:4!$9%n!t'4!$<5n!t'4modeK!$_R;!#t=w!$RM%!tD84Tru!$Ml/!$Kx11!v#x!$P}/!#N8j!t0,E!w-&__!t6~!t6&last!t6~!t6+wrap!t6~!t6$I!}q-!t:~!t:$F!#43&!v[~!v[+dmax!uG~!uG+check!t7~!t7+total!vX~!vX+head!uG~!uG+wbits!t7~!t7,size!t7~!t7,hav!t7~!t7-nex!}e~!}e%G!#IZ+!t8~eldsK!#Jl/!uN~!uN+!#M1$!t8~!t8+!#OJ$!y'~!y'+extra!t7~!t7$H!#S{+!uJ~!uJ+!t7~!t7,E!#[j%!uG~!uG,di!#>{~!#>{+!#49~!#49&E!#bS%!t6~!t6+len!#>v~!#>v'wor!#=e~!#=e'code!uG~!uG,san!xw~!xw,ba!#A>~!#A>$D!#LE$!t52!#Ku~!$vyh!vO8!#Ku0!t6}!#Ku0!t6}!#Ku0!t6y!#Ku8!t:y!#Ku5!v[}!#Ku0!uG}!#Ku1!t7}!#Ku1!vX}!#Ku0!uG}!#Ku1!t7~!#Ku0!t7~!#>b0!t7~!#>c0!t7y!#Ku6!t8y!#Ku:!uN}!#Ku2!t8}!#Ku2!y'}!#Ku1!t7y!#Ku7!t9~!t'%!v]~!v]+!uJ~!uJ,!#M04!uG~!#M00!uG}!#5L~!#5L&!#M04!t6}!#M00!t6}!#M00!xw}!#M01!uG}!#M00!t6}!#M00!t6y!#M03!t5$!#M0v!%F1q!xq8!#M1,!t7~!#M20!t7~!#M30!t7}J!#M44!t;}G!#M51!v^~!#M60!uI~!#M71!t8~!#M81!v[~!#M90!uI~!#M:1!t8~!#M;1!t8~!#M<1!t8~!#M=1!t8}H!#M>2!t9}L!#M?6!uP~!#M@2!t9~!#MA2!y0~!#MB1!t8}I!#MC3!#:I~!$IT+!uO~!uO0!#4K~!#4K/!va~!va-F!#N[0!uI~!#N\1!uI~!#N]0!vZ~!#N^0!t7~!#N_0!t7~!#N`0!x|~!#Na1!uI~!#Nb0!t7~!#Nc0!t7}E!#Nd/!t6+!#Ne~!$}b%!vRx!#Ne1!t7}!#Ne1!t7}!#Ne1!t7y!#Ne9!t;y!#Ne6!v^}!#Ne1!uI}!#Ne2!t8}!#Ne2!v[}!#Ne1!uI}!#Ne2!t8~!#Ne1!t8~!#>v1!t8~!#>w1!t8y!#Ne7!t9y!#Ne;!uP}!#Ne3!t9}!#Ne3!y0}!#Ne2!t8y!#Ne8b!#:I{d!#Ne4!uO~!#Ne3!t:$!$bTz!vX~!vX&!#6i~!#6i/!y#~!y#-!#Q'5!uI~di!#C~~!#C~,!#93~!#93'!#Q'5!t7}!#Q'1!t7}!#Q'1!x|}!#Q'2!uI}!#Q'1!t7}!#Q'1!t7y!#Q'4b!%+Am!$mL-2iw!&QGx5InfSt!%,?l!&En+5icore!s~p;IArmTypeKit;!t,$!&%n|3w_!s~x4HEAD!v4~!v4$c!%<6n!xA,8code_rng!v7uRI4q_!$x8l!v748!v7%!t0~9icr_fixed!t1|:!xL'!|ff4Spec8PngModel4Base4zarr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** Split conjunctions (never [<->]), closing each piece by an assumption when one fits. *)
Ltac csplit := repeat (first [assumption | match goal with |- _ /\ _ => split end]).

(** Reduce S5's monad up to the next macro (a stuck [abind] is left folded), and step over
    a macro with its equation [E : macro w = ARun v w']. *)
Ltac s5red := cbn [IS.abind IS.gs IS.gr IS.us IS.uc IS.ur IS.aret IS.aleave IA.set_mode].
Ltac s5step E := rewrite (abind_ARun _ _ _ _ _ E); s5red.

(** The flush tests both models make, at [FL = Z_NO_FLUSH]. *)
Lemma fl_trees_s5 : (IS.iv_flush_exits IS.ivar_ref && (FL =? Z_TREES)) = false.
Proof. reflexivity. Qed.
Lemma fl_trees_rt : (FL =? RI.Z_TREES) = false.
Proof. reflexivity. Qed.
Lemma fl_type_s5 : (IS.iv_flush_exits IS.ivar_ref && ((FL =? Z_BLOCK) || (FL =? Z_TREES))) = false.
Proof. reflexivity. Qed.
Lemma fl_type_rt : ((FL =? RBa.Z_BLOCK) || (FL =? RI.Z_TREES)) = false.
Proof. reflexivity. Qed.

(** S5's [wrap32] and RT's [u32] agree on all of [Z]. *)
Lemma wrap32_u32 : forall x, wrap32 x = RBa.u32 x.
Proof. intros x. rewrite wrap32_mod. reflexivity. Qed.

Ltac icore_destr H :=
  unfold icore, iw_rel in H; cbv zeta in H;
  destruct H as ((?Hcore & ?Hh & ?Hbt & ?Hn & ?Hv & ?Hn0 & ?Hv0 & ?Hlen & ?Hinr & ?Hput & ?Hleft
                  & ?Hp0 & ?Hl0 & ?Hol & ?Hor & ?Hz & ?Hi & ?Ho & ?Hr)
                 & ?Hret & ?Hbr & ?Hhr & ?H8 & ?Hin & ?Hot & ?Hpl & ?Hnv & ?Hout & ?Htot & ?Hstot
                 & ?Hwrap & ?Hwb & ?Hhd & ?Hsane & ?Hws & ?Hwh & ?Hwn & ?Hwin & ?Hfl & ?Hcodes & ?Hwbyte & ?Hobyte).

(* ------------------------------------------------------------------------- *)
(* Reading icore                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma icore_core : forall w q, icore w q -> ist_core_rel (IS.w_s w) (RI.q_st q).
Proof. intros w q H. icore_destr H. exact Hcore. Qed.

Lemma icore_ret : forall w q, icore w q -> RI.q_ret q = RBa.Z_OK.
Proof. intros w q H. icore_destr H. exact Hret. Qed.

Lemma icore_b8 : forall w q, icore w q -> RB.br_bits (RI.q_br q) <= 8 * RB.br_next (RI.q_br q).
Proof. intros w q H. icore_destr H. rewrite <- Hbt, <- Hn. exact H8. Qed.

Lemma icore_next0 : forall w q, icore w q -> 0 <= RB.br_next (RI.q_br q).
Proof. intros w q H. icore_destr H. rewrite <- Hn. exact Hn0. Qed.

Lemma icore_flags : forall w q, icore w q ->
  IS.is_mode (IS.w_s w) <> IS.HEAD -> IS.is_flags (IS.w_s w) = 0 /\ IS.is_check (IS.w_s w) = 1.
Proof. intros w q H. icore_destr H. exact Hfl. Qed.

Lemma icore_codes : forall w q, icore w q -> forall i, code_rng (RI.t_codes (RI.s_tab (RI.q_st q)) i).
Proof. intros w q H. icore_destr H. exact Hcodes. Qed.

Lemma icore_mode_eq : forall w q, icore w q -> IS.is_mode (IS.w_s w) = RI.m_val (RI.q_mode q).
Proof. intros w q H. exact (proj1 (proj1 (icore_core w q H))). Qed.

Lemma icore_last_eq : forall w q, icore w q ->
  IS.is_last (IS.w_s w) = RI.h_last (RI.s_hdr (RI.q_st q)).
Proof. intros w q H. exact (proj1 (proj2 (proj1 (icore_core w q H)))). Qed.

Lemma icore_length_eq : forall w q, icore w q ->
  IS.is_length (IS.w_s w) = RI.u_length (RI.s_cur (RI.q_st q)).
Proof. intros w q H. exact (proj1 (proj1 (proj2 (proj2 (icore_core w q H))))). Qed.

Lemma icore_mode_nh : forall w q, icore w q -> RI.q_mode q <> RI.M_HEAD ->
  IS.is_mode (IS.w_s w) <> IS.HEAD.
Proof.
  intros w q H Hq E. apply Hq. apply RI.m_val_inj.
  rewrite <- (icore_mode_eq w q H). exact E.
Qed.

(* ------------------------------------------------------------------------- *)
(* Outcomes and modes                                                        *)
(* ------------------------------------------------------------------------- *)

Lemma ok_ne_end : RBa.Z_OK <> RBa.Z_STREAM_END.
Proof. unfold RBa.Z_OK, RBa.Z_STREAM_END. discriminate. Qed.

Lemma step_leave_ok : forall sr q, RI.q_ret q = RBa.Z_OK -> step_ok sr (RI.InfLeave q).
Proof. intros sr q H. unfold step_ok. intros E. rewrite H in E. exfalso. exact (ok_ne_end E). Qed.

Lemma step_bad_ok : forall sr q, RI.q_mode q = RI.M_BAD -> step_ok sr (RI.InfCont q).
Proof. intros sr q H. unfold step_ok. intros E. contradiction. Qed.

Lemma step_cont_ok : forall w' q', inv w' q' -> step_ok (IS.ARun tt w') (RI.InfCont q').
Proof. intros w' q' H. unfold step_ok. intros _. exists w'. split; [reflexivity | exact H]. Qed.

Lemma imode_check : forall w q, RI.q_mode q = RI.M_CHECK -> imode w q.
Proof. intros w q E. unfold imode. rewrite E. exact I. Qed.
Lemma imode_stored : forall w q, RI.q_mode q = RI.M_STORED -> imode w q.
Proof. intros w q E. unfold imode. rewrite E. exact I. Qed.
Lemma imode_table : forall w q, RI.q_mode q = RI.M_TABLE -> imode w q.
Proof. intros w q E. unfold imode. rewrite E. exact I. Qed.
Lemma imode_type : forall w q, RI.q_mode q = RI.M_TYPE -> imode w q.
Proof. intros w q E. unfold imode. rewrite E. exact I. Qed.
Lemma imode_len_ : forall w q, RI.q_mode q = RI.M_LEN_ -> tviews_blk w q -> imode w q.
Proof. intros w q E H. unfold imode. rewrite E. exact H. Qed.
Lemma imode_copy : forall w q, RI.q_mode q = RI.M_COPY ->
  0 <= IS.is_length (IS.w_s w) < 65536 -> imode w q.
Proof. intros w q E H. unfold imode. rewrite E. exact H. Qed.
Lemma imode_copy_ : forall w q, RI.q_mode q = RI.M_COPY_ ->
  0 <= IS.is_length (IS.w_s w) < 65536 -> imode w q.
Proof. intros w q E H. unfold imode. rewrite E. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* Bit-reader moves                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma brel_wset_s : forall w s b, brel w b -> brel (IS.wset_s w s) b.
Proof. intros w s b H. unfold brel in *. cbv zeta in *. autorewrite with s5w. exact H. Qed.

Lemma icore_wbr : forall w q b',
  icore w q -> brel (wbr w b') b' ->
  RB.br_in b' = RB.br_in (RI.q_br q) ->
  RB.br_next b' + RB.br_have b' = RB.br_next (RI.q_br q) + RB.br_have (RI.q_br q) ->
  RB.br_bits b' <= 8 * RB.br_next b' ->
  icore (wbr w b') (RI.qset_br q b').
Proof.
  intros w q b' H Hb Hin' Hsum H8'.
  destruct Hb as (_ & _ & _ & _ & Hn0' & Hv0' & Hnv' & Hbt' & Hhr' & _).
  rewrite wbr_r in Hn0', Hv0', Hnv', Hbt', Hhr'.
  cbn [setbr IS.ir_next IS.ir_have IS.ir_bits IS.ir_hold] in Hn0', Hv0', Hnv', Hbt', Hhr'.
  icore_destr H.
  unfold icore, iw_rel. cbv zeta.
  rewrite wbr_s, wbr_c, wbr_r. setbr_cbn.
  cbn [RI.qset_br RI.q_st RI.q_z RI.q_br RI.q_ob RI.q_in RI.q_out RI.q_ret].
  rewrite Hin'.
  csplit; try reflexivity; lia.
Qed.

Lemma nb_go_inv : forall f n b b', RI.inf_nb_go f n b = RI.NBOk b' ->
  RB.br_bits b' - 8 * RB.br_next b' = RB.br_bits b - 8 * RB.br_next b.
Proof.
  induction f as [|f IH]; intros n b b' Hf; cbn [RI.inf_nb_go] in Hf.
  - destruct (RB.br_bits b <? n); [discriminate|]. injection Hf as <-. reflexivity.
  - destruct (RB.br_bits b <? n).
    + destruct (RB.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      pose proof (RB.br_pullbyte_step b b1 Hp) as (_ & Hn1 & Hb1 & _).
      rewrite (IH n b1 b' Hf). lia.
    + injection Hf as <-. reflexivity.
Qed.

Lemma icore_needbits : forall w q b b' n,
  icore w q -> RI.q_br q = b -> 0 <= n <= 32 -> RI.inf_nb n b = RI.NBOk b' ->
  IA.NEEDBITS n w = IS.ARun tt (wbr w b') /\ icore (wbr w b') (RI.qset_br q b') /\ n <= RB.br_bits b'.
Proof.
  intros w q b b' n H Eb Hn Hf. subst b.
  destruct (needbits_sim w (RI.q_br q) b' n (icore_brel w q H) Hn Hf) as (E & Hb' & Hle & Hin & Hsum).
  split; [exact E|]. split; [|exact Hle].
  apply icore_wbr; [exact H | exact Hb' | exact Hin | exact Hsum |].
  pose proof (nb_go_inv _ _ _ _ Hf). pose proof (icore_b8 w q H). lia.
Qed.

Lemma icore_dropbits : forall w q b n,
  icore w q -> RI.q_br q = b -> 0 <= n <= RB.br_bits b ->
  IA.DROPBITS n w = IS.ARun tt (wbr w (RB.br_dropbits n b))
  /\ icore (wbr w (RB.br_dropbits n b)) (RI.qset_br q (RB.br_dropbits n b)).
Proof.
  intros w q b n H Eb Hn. subst b.
  destruct (dropbits_sim w (RI.q_br q) n (icore_brel w q H) Hn) as (E & Hb').
  split; [exact E|].
  apply icore_wbr; [exact H | exact Hb' | reflexivity | reflexivity |].
  pose proof (icore_b8 w q H). cbn [RB.br_bits RB.br_next RB.br_dropbits]. lia.
Qed.

Lemma icore_bytebits : forall w q b,
  icore w q -> RI.q_br q = b ->
  IA.BYTEBITS w = IS.ARun tt (wbr w (RB.br_bytebits b))
  /\ icore (wbr w (RB.br_bytebits b)) (RI.qset_br q (RB.br_bytebits b)).
Proof.
  intros w q b H Eb. subst b.
  destruct (bytebits_sim w (RI.q_br q) (icore_brel w q H)) as (E & Hb').
  split; [exact E|].
  apply icore_wbr; [exact H | exact Hb' | reflexivity | reflexivity |].
  pose proof (icore_b8 w q H).
  pose proof (icore_brel w q H) as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  assert (0 <= Z.land (RB.br_bits (RI.q_br q)) 7) by (apply Z.land_nonneg; right; lia).
  unfold RB.br_bytebits. cbn [RB.br_bits RB.br_next RB.br_dropbits]. lia.
Qed.

Lemma icore_initbits : forall w q b,
  icore w q -> RI.q_br q = b ->
  IA.INITBITS w = IS.ARun tt (wbr w (RB.br_initbits b))
  /\ icore (wbr w (RB.br_initbits b)) (RI.qset_br q (RB.br_initbits b)).
Proof.
  intros w q b H Eb. subst b.
  destruct (initbits_sim w (RI.q_br q) (icore_brel w q H)) as (E & Hb').
  split; [exact E|].
  apply icore_wbr; [exact H | exact Hb' | reflexivity | reflexivity |].
  pose proof (icore_next0 w q H). cbn [RB.br_bits RB.br_next RB.br_initbits]. lia.
Qed.

Lemma icore_bits : forall w q b n, icore w q -> RI.q_br q = b -> 0 <= n <= 32 ->
  IA.BITS n w = IS.ARun (RB.br_bits_of n b) w.
Proof. intros w q b n H Eb Hn. subst b. exact (bits_sim w _ n (icore_brel w q H) Hn). Qed.

Lemma icore_hold : forall w q b, icore w q -> RI.q_br q = b -> IA.HOLD w = IS.ARun (RB.br_hold b) w.
Proof. intros w q b H Eb. subst b. exact (hold_sim w _ (icore_brel w q H)). Qed.

(* ------------------------------------------------------------------------- *)
(* State writes                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma icore_st : forall w q s' st',
  icore w q -> ist_core_rel s' st' ->
  IS.is_total s' = IS.is_total (IS.w_s w) -> IS.is_wrap s' = IS.is_wrap (IS.w_s w) ->
  IS.is_wbits s' = IS.is_wbits (IS.w_s w) -> IS.is_havedict s' = IS.is_havedict (IS.w_s w) ->
  IS.is_sane s' = IS.is_sane (IS.w_s w) -> IS.is_wsize s' = IS.is_wsize (IS.w_s w) ->
  IS.is_whave s' = IS.is_whave (IS.w_s w) -> IS.is_wnext s' = IS.is_wnext (IS.w_s w) ->
  IS.is_window_blk s' = IS.is_window_blk (IS.w_s w) ->
  RI.w_win (RI.s_win st') = RI.w_win (RI.s_win (RI.q_st q)) ->
  (IS.is_mode s' <> IS.HEAD -> IS.is_flags s' = 0 /\ IS.is_check s' = 1) ->
  (forall i, code_rng (RI.t_codes (RI.s_tab st') i)) ->
  icore (IS.wset_s w s') (RI.qset_st q st').
Proof.
  intros w q s' st' H Hc E1 E2 E3 E4 E5 E6 E7 E8 E9 Ew Hf Hcd.
  icore_destr H.
  unfold icore, iw_rel. cbv zeta. autorewrite with s5w.
  cbn [RI.qset_st RI.q_st RI.q_z RI.q_br RI.q_ob RI.q_in RI.q_out RI.q_ret].
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, Ew.
  csplit.
Qed.

Lemma icr_mode : forall s st m,
  ist_core_rel s st -> ist_core_rel (IS.iset_mode s (RI.m_val m)) (RI.set_mode st m).
Proof.
  intros s st m (Hh & Hw & Hc & Ht & Hb).
  unfold ist_core_rel. unfold hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  autorewrite with s5i_mode.
  cbn [RI.set_mode RI.s_hdr RI.s_win RI.s_cur RI.s_tab RI.s_bld RI.h_mode RI.h_last RI.h_wrap
       RI.h_havedict RI.h_flags RI.h_dmax RI.h_check RI.h_total RI.h_head].
  destruct Hh as (_ & Hh).
  exact (conj (conj eq_refl Hh) (conj Hw (conj Hc (conj Ht Hb)))).
Qed.

Lemma icr_last : forall s st v,
  ist_core_rel s st -> ist_core_rel (IS.iset_last s v) (RI.set_last st v).
Proof.
  intros s st v (Hh & Hw & Hc & Ht & Hb).
  unfold ist_core_rel. unfold hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  autorewrite with s5i_last.
  cbn [RI.set_last RI.s_hdr RI.s_win RI.s_cur RI.s_tab RI.s_bld RI.h_mode RI.h_last RI.h_wrap
       RI.h_havedict RI.h_flags RI.h_dmax RI.h_check RI.h_total RI.h_head].
  destruct Hh as (Hm & _ & Hh).
  exact (conj (conj Hm (conj eq_refl Hh)) (conj Hw (conj Hc (conj Ht Hb)))).
Qed.

Lemma icr_length : forall s st v,
  ist_core_rel s st -> ist_core_rel (IS.iset_length s v) (RI.set_length st v).
Proof.
  intros s st v (Hh & Hw & Hc & Ht & Hb).
  unfold ist_core_rel. unfold hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  autorewrite with s5i_length.
  cbn [RI.set_length RI.s_hdr RI.s_win RI.s_cur RI.s_tab RI.s_bld RI.u_length RI.u_offset
       RI.u_extra RI.u_back RI.u_was].
  destruct Hc as (_ & Hc).
  exact (conj Hh (conj Hw (conj (conj eq_refl Hc) (conj Ht Hb)))).
Qed.

Lemma icr_fixed : forall s st,
  ist_core_rel s st -> ist_core_rel (IA.fixedtables s) (RI.fixedtables st).
Proof.
  ltac2:(KReplay.run1z (kr_t_IArmTypeKit ()) [] "#&uSp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g001Tg0031S10f1f0O2g004OS11g004jS12f2g006CS13f1O1O2Q!sA$7]S14!sA$96S15!sA/:PS16!sA$;iS17!sA/=CS18!sA$>\S19!sA%g00@6S1:!s>$AOS1;!s>%!s$%Q10g00BiS1<f3O1g00DJS1=f2O1O2f0Q12f4Q13f3!t4&Q14f5Q15f4!s7+6f5Q17!s7-8f5Q19!s7':f5Q1;!s4%!tB'!sm$6Q15f5!sm-6Q17!s7-8f6Q19!s7':f6Q1;!s4%!u/&Q1<f7O1Q1=f6!t}'4f8Q15f7!s}-9Q17f8!s}-9Q19!s7':f9Q1;!s4%!tj+6f:Q17f9!sZ-:Q19!s7':f:Q1;!s4%!tW+;!tW%:!tW'6f<Q17f;!sj-=Q19f<!sj'=Q1;!s4%!sG+>Q19f=!sG'>Q1;!s4'!t1$?!t1%>!t1'8f@Q19f?!sW'AQ1;f@O!xb%EjS1>g00FHS1?g00FfS1@g00HBS1Ag00I`S1Bg00K=S1CfBg00LZS1DO2S1Eg00N4S1Fg00NRS1Gg00O7S1HQ1Hg00O\S1IO1!s$%S1JO2S1Kg00PAS1LO2S1MO1Q1?!uJ$1g00Q[S1NQ!tS$R5S1Og00SQS1PQ1AQ1BQ1CfCQ!tG%QQ!st%RQ!so%SQ1FQ1GQ1HQ!t@'S1TO2S1U!zi$ToS1Vg00VIS1WQ13g00WdS1Xg00YES1Yg00ZfS1Zg00\FS1[!u]$]fS1\O2!t9$g00_CS1]O2Q!s~%^O1S1_!t7%`O3S1a!u=$!u5&``S1bQ!tK&b<S1cQ1_O1S1dO3S1e!sQ/cWS1f!sQ'e3S1g!sQ&hO3S1i!sQ/fNS1j!sQ'gnS1k!sQ&lO3S1m!sQ/iMS1n!sQ'jjS1o!sQ&pO3S1q!sQ/lFS1r!sQ'mbS1s!sQ&tO3S1u!sQ/o=S1v!sQ&10ZS1w!sQ&xO3S1y!sQ-126S1z!sQ'3SS1{!sQ&|O3S1}!sN+4oS1~!sN'6KS20!sN%21O3!~e'!s$'S2!{f%!t4,7fS23!sd'9CS24Q15Q!wc$25O1S26O3S27!sY/:_S28!sY'<<S29Q!sQ%:O3S2;!sQ/=XS2<!sQ'?5S2=!sQ&>O3S2?!sQ/@QS2@!sQ'AnS2A!sQ&BO3S2C!{F$1CJS2Dg01CcS2EQ1Ng01D<S2Fg01D^S2G!sc$EkS2H!sp'GMS2IQ2GO1O3O1!sY%GoS2Jg01HOS2K!t4$g01IkS2LO3S2MO2Q2M!ti/JKS2!s1&K]S2OQ!|_/D!|_%2P!|_%2Q!|_%2R!{M$O1S2SO2S2Tg01M;S2U!|v$IO1Q!w0&XQ1YQ1ZQ1[fCQ!|<+Q!|7+O1S2VO1O2S2WO3!u}%M[S2XQ29Q2VO1S2YQ2TO2g01N7S2ZQ2Sg01OOS2[!sF&\g01PiS2]Q2YO4O2O2pB1000S2^!y1/_!y12QGS2`!vf'ReS2aQ17!y1&bO1S2cO3S2d!sY/TBS2e!sY'U`S2fQ!sQ%gO3S2h!sQ/W=S2i!sQ'XZS2j!sQ&kO3S2l!sQ/Z6S2m!sQ'[RS2ng01\dS2o!sY$O1S2pO3!sU%f0g01^?S2q!su&rO3S2sO!#;V-1g01_YS2tg01a6S2u!t&'bUS2vQ19!u[&wO1S2xO2S2!}O$!sV$d3S2!}L+eSS2{Q!sN%|O2S2}!u,/g2S2!}O+hQS30!sQ%31O3S32!sQ/ioS3!}<+kOS34!sQ&5O3S36!sQ/lnS37!sQ'nJS38!sQ&9O3S3:!sQ+Q!zq'oeS3;!sW$S3<O2g021BS3=O3S3>!v&$22ZS3?Q3<g0242S3@!sw&AQ2]Q3=O4S3B!tM'25NS3C!tM&26jS3D!sT&E!#3t2!u'-28ES3F!s\'9bS3GQ1;!w+%3HO1S3IO3S3J!sY/;>S3K!sY'<ZS3LQ!sQ%MO3S3N!sQ/>5S3O!sQ'?RS3P!sQ&QO3S3R!sQ/@nS3S!sQ'BJS3T!sQ&UO3S3V!v\42CeS3W!v\&X!v\$EAS3YO3S3Z!y'$ZQ3Xg02FXS3[!sr&\!vW$YO4S3]!su2H3S3^!su$!sr$IOS3_!vW1S3`O2S3a!s4%i201zpB0120Q1>!sj%JfS3bQ!#>9,!#7{$!}v+!}I%!||%!|W-f0Q2pO3S3c!tb&1@Q1SO1Q!|1$3d!w~+!tJ'!tE2LCS3e!tEUQ3b!t5&!tK$fQ3dO2S3g!ud'h!se'!|r%!|P$!|'%!{^%!{9%!zi$Q!zF'f0Q3EO3S3iO!z113`!s1'!u3+g02M`S3jg02NnS3k!u8%3j!u83!tWJ!x=-f0O2S3lQ!|Z%m!sJ$!ti$!|G-n!u{'e!u{%!u,%o!u,<i211a!u2$1Q1>Q!u,$PLS3p!u,mQ3k!tZ$S3qO2!u3&r!u3%Q3q!u40sQ!ty%S3t!t|,S3u!sT$!}d$!}?%!|r%!|M%!{}%!{_+3lQ3_O3S3v!uj1!s$%!u`2QiS3w!u`A!tKA!tB,!}X$x!sd$Zf0Q!}J/y!v+1p!v+$O2!tv&z!tvA!{q$SFS3{!{q;!wXD!{%+9O3S3|Q!v{/!uSE!u+&w!x2&}O2!uc&~!uc%Q3}!ud/40Q!uI%S41!uL8!~?,TcS42!uLaQ3{!{N&9O3S43!uR$S44!t@'S45!uX9!v2+UO3S46Q!t{DV@S47!t{A!t:5!t4+QO3S48!u,,42!u,&!tM$9!tM$S4:!tP@W^S4;!tPM!tJ+MO3S4<!tJ-7!tJ&!tc$=Q4:O2S4>!tH>Y;S4?!tHG!tB+IO3S4@!tB-;!tB&!t[$AQ4>O2S4B!t@9Q1T!y#Q!tE+5O3Q!xk,!tM-?!tM&!tf$CQ4BO2S4D!ue:ZYS4E!zVP!tO+1O3S4F!tG,1T!tc$S4G!tf$S4H!ti&!tK6g02\9S4Ig02]XS4J!tP%4I!tPCtf0Q2|O2S4K!uh-E!uh&!t`$LQ4HO2S4M!tJ2i221c!tO$2Q1>Q!tJ$_9S4N!tJE!tD$xO2S4O!s6%Q4J!#<f%!tZ$PQ4MO2S4Q!uc52!w0+`YS4R!#=yI!w&'2kO3S4SQ!#=h&!t_+Q4N!tO&!te$TQ!tJ+S4U!xW8b7S4V!tMD!tG+gO3S4W!s9+Q4R!t>&!t`$X!t`$S4Y!w&%!t@9cVS4Z!t@>!t:+cO3S4[!t:-V!t:&!tS$\Q4YO2S4]!t882FQ!#QP$2e5S4^!t=%!s;&!tB,11Q!#Sm$!#SH$!#R{$2C!s+$DQ2EQ1N!s['f0Q!#R2-2!xG$_Q!#O4-!u6/Q4Z!t{&!u<$`Q!tv+S4aO!z5$31o!t~$3!#<y'fXS4b!#<y4!ttNQ4^!tE&!tz4c!#Sg-!#B'%1O2S4dQ!#RC%Q2XQ2YQ4dO2Q2Zf1Q2\Q!#Qv44e!uh-!uB%!#=@1h7S4f!xO5!u=8!x[+BO3S4gQ11Q!tx7Q4bQ2RO1S4hO2S4i!u%3i!u%$Q4h!u&:jO2S4k!u,7!zV,iUS4l!u,D!u#+>O3S4!#]T+Q4f!w@&!u@$nQ4kO2S4o!t@?k3S4p!t@>!t:+:O3S4!#^=+Q4l!t:&!tS$rQ4oO2S4s!t8=lQS4t!t88!t2+6O3S4!#^v+Q4!#C&$!tK&vQ4sO2S4w!t0;moS4x!t0/11Q!#b<%!#ao$!#aJ$!vO%!uA%!t;%!#_f$}!tW,1O3S4y!y{,O!|k6t!tj&!u'$zQ4wO2S4{!th$S4|!tk4oLS4}!tk]!th&1|O3S4~!tR'x!tR&1O3S50!t~4!tU530jS51!tUW!tO'xO3S5!#=j-}!tR%!th$53Q50O2S54!tXE2HS55!tXQ!tR'tO3S5!#ET,51!tR&!tk$7Q54O2S58!tPC3eS59!tPK!tJ'pO3S5!#Mr,55!tJ&!tc$;Q58O2S5<!tHA5CS5=!tHE!tB'lO3S5>!tB-9!tB&!t[$?Q5<O2S5@!t@?6dS5A!t@?!t:'hO3S5B!t:-=!t:&!tS$CQ5@O2S5D!t8=8AS5E!t89!t2'dO3S5!#B},5A!t2&!tK$GQ5DO2S5H!t0;9^S5I!t03!t&'`O3S5!#HH+Q5!#B`%!tC%KQ5HO2S5L!t$6Q1@Q1K!s{4Q5I!sh&!t%$MQ5LO2S5NQ11Q4{!sP&4`!s+$\!s+$XQ11Q3fQ!#b],!#?n6Q3b!t>/!sxE!#Z_-R!#Z_&5O!t3Be!t3P!t0%3b!t0&!yw$PQ5OO2S5Q!t,%S5R!se'T!s+$P!s+$L!s+$G!s+$3!t~$!#V\$sQ!#ZM3!#Ii63jQ3k!ty%!#?_$!ty/!t@K!#Z'$!#Ys-R!#Ys&5S!tSA!#W4%Q3p!tSb!tJ%!#Yi+RO1S5T!#Yi&5U!tq$?Q5T!#Yi-5VQ!to%S5W!tr,S5!wZ$4C!s+$A!s+$=!s+$9!sl$~!s2$0Q!#Y[DQ3w!uMA!t8Bx!s+$!#Y84R!#Y8+5Y!tSA!#U|%!zJ9!vzD3|Q!v8/!t{?!tr0w!wG&Z!#X~&5[Q11Q2ZQ5Z!#X~-5\Q!u7%S5]!u:8!|^'42!u:\!zT&{!zT&9O3S5^!uM&S5_!t;%S5`!uS:6Q!tiC7!tiA!t$6!#XZ1R!#XZ&5a!t;$S5b!t>?;!t>N!#XH1R!#XH&5cQ5bO2S5d!t6=?!t6H!#X61R!#X6&5eQ5dO2S5f!t-;E!xAQFQ!ws'!t@-?!t@&IO3S5gQ5fO2S5h!t>54IQ1L!#U%%!t9?!#VC1R!#VC&5i!tL$S5j!tO$!t12!#V>%Q4N!uI%!t6?!#V/&1L!#V&$5kQ5jO2S5l!s~:1!#Sr$!#9DHSQ!#8~&!sD&!#Up%R!#Up&5mQ!t8+S5n!w^7V!t;E!#U^1R!#U^&5o!tN$S5p!vE%!t-8Z!t-?!#UL1R!#UL&5qQ5pO2S5r!s~8!#Rd-K!#UG0!t0%11Q4z!s+$v!s+$r!s+$n!s+$_Q4j!w>'!#T{5R!#T{&5sQ!tM+S5t!tP+!#Tv%Q4b!#8<4!tF>!#Tq7R!#Tq65uQ!#T'/!tJ-!#83&4f!vt5!tJ9g!sG$u!#Sq9QO1S5vO2S5w!#Sq15w!#Sq$5v!#Sq85!yu$y!ts7!xi+l!tsE!#S_1R!#S_&5zQ5yO2S5{!t->p!t-?!#SM1R!#SM&5|Q5{O2S5}!s~<t!s~9!#S;1R!#S;&5~Q5}O2S60!sv:x!sv/11Q5!wR$5K!s+$G!s+$C!s+$!t?%;!s+$7!s+$3Q!#S%ER!#S%&61Q60O2S6!tV%S63!tY3}!tY\!#Ro/R!#Ro&64!tl4!tC451!tCW!#R]1RO!#R]%65Q64O2S66!tFD5!tFQ!#RK1!t@$xO3S67Q66O2S68!t>B9!t>K!#R91!t8$tO3S69Q68O2S6:!t6@=!t6E!#R#1!t0$pO3S6;Q6:O2S6<!t->A!t-?!#Qm1!t$$lO3S6=Q6<O2S6>!s~<E!s~9!#Q[1!sx$hO3S6?Q6>O2S6@!sv:I!sv3!#QI1!sp$dO3S6AQ6@O2S6B!sn71@Q1E!sn/!sh&I!sh&`O3S6CQ6BO2S6DQ11Q6!}:'5s!s+$q!s+$o!s+$P!#QI-!#;Y73b!t>/!sxD!#QI/Q!#QI&6E!t3Be!t3P!t0%3b!t0&!yA$FQ6EO2S6G!t,%S6H!se'm!s+$k!s+$iQ1!#HJ&5^!s+$U!s+$V!#QI4!#C16!#QI%E!#<7'!ty/!t@J!#QI5Q!#QI&6I!tSA!#QI-!tS`!tJ%!#QI+QO1S6J!#QI&6!|K$3?Q6J!#QI-6LQ!to%S6M!tr,S6N!s~$!#=R$e!s+$c!s+$a!s+$[!s+$\!#QIJ!uM?!t8A!#QI;Q!#QI+6O!tSA!#NL%!zJ9!vzD3|Q!v8/!t{?!tr0w!wG&P!#QI&6QQ!#QI$6P!#QI-6RQ!u7%S6S!u:8!#<$'2!u:\!zT&{!zT&9O3S6T!uM&S6!#\>%S6V!uS946Q!tiC7!tiA!t$5!#QI2Q!#QI&6W!t;$S6X!t>?;!t>M!#QI2Q!#QI&6YQ6XO2S6Z!t6=?!t6G!#QI2Q!#QI&6[Q6ZO2S6\!t-:1J!x<K4FQ!wn'!t;-?!t;&IO3S6]Q6\O2S6^!t95!#P9%E!#P9'!t>8!#P9$!t>%!#8>%J!#QD$6_!tL&S6`O2Q!t12!#PD-!#8?G4SQ!#7y&!sD&!#PD%Q!#PD&6aQ!t8+S6b!vY64V!t;D!#PD2Q!#PD&6c!tN$S6d!tQ$!t-9Z!t->!#PD2Q!#PD&6eQ6dO2S6f!s~8!#N7-E!#PD0!t0%11Q6!u8%~!s+$|!s+$!#Jm$_Q5x!w>'!#PD5Q!#PD&6gQ!tM+S6h!tP+!#PD-!#772!tF>!#PD7Q!#PD66i!#PD0!tJ-!#PD-!vt3!tJ8!#PD$6i!#PD9PO1S6jO2S6k!#PD16k!#PD$6j!#PD86lO2S6m!ts7!xi+l!tsD!#PD2Q!#PD&6nQ6mO2S6o!t->p!t->!#PD2Q!#PD&6pQ6oO2S6q!s~<t!s~8!#PD2Q!#PD&6rQ6qO2S6s!sv:x!sv/11Q6C!s+$A!s+$!t3%=!s+$;!s+$9!s+$7!s+$5!#PDFQ!#PD'tQ6sO2S6u!tV$S6v!tY3}!tY\!#PD/Q!#PD'w!tl4!tC451!tCV!#PD2QO!#PD&xQ6wO2S6y!tFD5!tFP!#PD2!t@$xO3S6zQ6yO2S6{!t>B9!t>J!#PD2!t8$tO3S6|Q6{O2S6}!t6@=!t6D!#PD2!t0$pO3S6~Q6}O2S70!t->A!t->!#PD2!t$$lO3S71Q70O2S7!s~=E!s~8!#PD2!sx$hO3S73Q72O2S74!sv:I!sv2!#PD2!sp$dO3S75Q74O2S76!sn71@fB!sm/!sg&I!sg&`O3S77Q76O2S78!u-$u!u7'!#6\$e!s+$c!s+$F!#PC-!#;X73b!t=-!swD!#PB,fC!#PA&79!t1Be!t1O!t-%3b!t-%pO3Q79O2S7!#Wa%S7;!sa'!#K{$k!s2$_Q!#G='6T!s+$K!s+$L!#P<4!#B%63jQ3k!tt$!#<-$!tt/!t?J!#P;3!u7$3EO3S7<!tQA!#P:+!tQa!tH%!#P9&fC!#Mc$=O3S7!~H$3!s='!#P9,Q!tk%S7!$KC,S7!~}%]!s+$[!s+$Y!s+$W!s+$Q!s+$R!#P6H!uI@!t7A!#P59!uO'_O3S7@!tQA1?Q3{!z=:!vtD3|Q!v5/!ty?!tp0w!tp'YO3S7AQ!#P/$!s=%!#P3,Q!u3%S7B!u68!#;l'2!u6[!zH&{!tF%9O3!uE-S7CO2S7D!uK946Q!tdC7!td@!t#5!#P&0!ta%UO3!t6$S7E!t9?;!t9L!#O}0!t3%QO3Q7EO2S7F!t1=?!t1F!#Ox0!t'%MO3Q7FO2S7G!t%74IQ1D!#N\%!x%84OQ7C!#Od0!t#%IO3Q7GO2S7H!s}0!#NU+!#6SH4SQ!#69&!sD&2tQ1DQ2xO2!tI%7HO2S7I!v47V!t2C!#NK0!#7Y$kO3!tA$S7J!tD$!t%9Z!t%=!#NF0!s{%gO3Q7JO2S7K!sy8!#L5+!s~$!#NA,!t'%11Q6t!s+$r!s+$p!s+$!#w_&6l!x',!sT&!tM&Z!tM%cO3Q!tH+S7L!tK+!#N=+!#5>3!tA>!#N<5!t6%!#N;+S7M!#N>$7N!#N>0!tK-!#N>+!vk4!tK8!#N=$7N!#N=7fDO1O2S7O!#N917O!$LJ%!sH$!#N=7O2S7P!to7!x\+l!toC!#N90!v'%BO3Q7PO2S7Q!t%>p!t%=!#N40!s{%>O3Q7QO2S7R!sy<t!sy7!#N/0!ss%:O3Q7RO2S7S!sq:x!sq-11Q77!s+$5!s+$!w'$7!t~%~!s+$|!s+$z!s+$x!#N&D!tS%6O3Q!tN+S7T!tQ3}!tQ[!#Mz,!t8%1O3S7U!tc4!tA451!tAU!#Mx0!t>$1|O3Q7UO2S7V!tAD5!tAO!#Ms0!t;%xO3Q7VO2S7W!t9B9!t9I!#Mn0!t3%tO3Q7WO2S7X!t1@=!t1C!#Mi0!t'%pO3Q7XO2S7Y!t%>A!t%=!#Md0!s{%lO3Q7YO2S7Z!sy<E!sy7!#M_0!ss%hO3Q7ZO2S7[!sq:I!sq1!#MZ0!sk%dO3Q!sf61Q2tQ2u!#8M$vQ19fAO!%BZ&!sA$z!sA%{!sA2!#5\%~!#7f$0!sD,!$CW,33!sD%4!sD9!#AA$38!sD8!#DB%;fB!#H]'Q!#HZ%!#@f$3@!s^+!#Hc'!t#&C!sG%D!t#-!zZ01!~m-5I!v=%VQ1WQ1!u#$!tY3!v`'c!sF,3!wk5g!sD9!x~&k!sD9!zA&o!sD9!{d&s!sD9!}7&w!sD8!~j'{!sD0!sA%!#4E%0!sA-!v=/O!#60:4Q15!t86!#7{%9!sD9!#96%=!sD9!#:Q%A!sD22DQ7MQ1NQ2JQ2K!sC+Q2LO3S7\O2Q7\!sl,7OQ!%8:2fC!ss$2!su&X!tm&!s<$S7]!#=43[!sD+Q2]Q7]!#==0!v49!#@r%aQ17!uP6!#B_%f!sD9!#Cz%j!sD8!#Ts&nQ2o!sG,!x/,!#VC&q!sd-!tq2!#F'$1\O2S7^!s7'LQ1]O2S7_!t9,1JQ1JO3S7`!s:-TQ1TO3S7!#wm,!#L{&!}b$!u#-!#S#3@!sG+!}K3!#U/%D!sh-!z26!v=%!#IC%GQ1;!v[6!#Jb%L!sD9!#L,%P!sD9!#MX%T!sD2!#P|3[!sG+!#Q,1!s$3f!#6?&!y^$vQ19!z:'Q!#6?'EO!#6?&D!sA,!t_%2~!sD$!#6?$D!xx43!sD%4!sD97!sD%8!sD8!#6?'E!#6?5E!wr+D!wr7C!sG%D!t#-!wp3!uP%F!uP+E!uP6F!uP+E!uP6F!uP+!sD57!sD%8!sD8!uP+F!uP6F!uP+E!uP9F!uP+E!uP3!t1$!t4'5IfG!#8g-F!sT$!tW05E!sI%c!sF,!sD/A!sD%g!sD9=!sD%k!sD99!sD%o!sD95!sD%s!sD91!sD%w!sD84}!sD%{!sD0!sA%x!sA$!#8g$F!xe5O!#8g5G!#6p'!t85p!sD%9!sD9l!sD%=!sD9f!sD%A!sD2!#Oh6!sO$!%K>/!#9,+!sa$!#9,%bO2Q7bQ!y]24bfH!#O$$c!#9<4G!tH$!#9<2!s<$S7dQ7c!#9<'HO!#9<&!sD$Q2]Q7d!#9<H!u6$aQ17!u}6V!sD%f!sD9R!sD%j!sD83b!sD%!#9<&!sG%!x\,1@!sF%q!sd-!tq2!#91$!#8~$!#8p$!#8b1G!}[+!tM4!#d}'G!}[4!s:$!}[&!wg&!#8y2G!}[+!zF8!uz-?!sR%GQ1;!v@6;!sD%L!sD97!sD%P!sD92!sD%T!sD8!#c9'G!#c9'Q!#98'!s^$[!s^+!#98'!sa0p!sa'_!|t5O2O2f0!#6b%!yq${Q1!~q$!#6b3I!#6b'H!xp43!sD%4!sD97!sD%8!sD8!#6b'I!#6b5I!x,+H!x,7C!sG%D!t#-!x%72~fJ!u3+I!u36J!u3+!sD57!sD%8!sD8!u3+J!u36J!u3+I!u39J!u3+IO!{|7!sO%5IfK!#8m-J!sR$!tU05E!sI%c!sF,!sD/A!sD%g!sD9=!sD%k!sD99!sD%o!sD95!sD%s!sD91!sD%w!sD84}!sD%{!sD0!sA%x!sA$!#8m$J!xF3!vA64t!sW%4Q15!t86p!sD%9!sD9l!sD%=!sD9f!sD%A!sD2!#8m6!sO$!#8m9!sa$!#8m%eO2Q7!$w~+!#8m+L!#8m$f!#8m4K!tH$!#8m2!s<$S7gQ7f!#8m'LO!#8m&!sD$Q2]Q7g!#8mH!u6$aQ17!u}6V!sD%f!sD9R!sD%j!sD83b!sD%!#8m&!sG%!x\,1@!sF%q!sd-!tq2!#8mCK!}Y+!tM4!#8m'K!#8m5K!}Y+!wg&!#8m2K!}Y+!zF8!uz-?!sR%GQ1;!v@6;!sD%L!sD97!sD%P!sD92!sD%T!sD8!#8m'K!#8m5!s^$[!s^+!#8m:K!#8mB!sV&~!yt$!#6E$K!xU43fM!#6E'L!sD47!sD%8!sD8!#6E'M!#6E5M!wj+L!wj7C!sG%D!t#-!wd533fN!tk+M!tk6N!tk+M!tk<N!tk6N!tk+M!tk9N!tk+M!tk/!t,$!t0'5IfO!#80-NO1!tS35E!sI%c!sF,!sD/A!sD%g!sD9=!sD%k!sD99!sD%o!sD95!sD%s!sD91!sD%w!sD84}!sD%{!sD0!sA%x!sA$!#80$N!w|1!x+0!sr+t!sW%4Q15!t86p!sD%9!sD9l!sD%=!sD9f!sD%A!sD2!#806!sO$!#809!sa$!#80%hO2Q7!%Gw+!#80+P!#80$i!#804O!tH$!#802!s<$S7jQ7!%?g&!sj$!#80%!sD$Q2]Q7j!#80H!u6$aQ17!u}6V!sD%f!sD9R!sD%j!sD83b!sD%!#80&!sG%!x\,1@!sF%q!sd-!tq2!#80CO!}W+!tM4!#80'O!#805O!}W+!wg&!#802O!}W+!zF8!uz-?!sR%GQ1;!v@6;!sD%L!sD97!sD%P!sD92!sD%T!sD8!#80'O!#805!s^$[!s^+!#80:O!#80H33!yt$!#5}$O!xU47fQ!wL+P!tu:;fQ!#5}5Q!wL+P!wL7C!sG%D!t#-!th%g03;;S7!$R:-OfR!#6&-Q!z&,!sI+b!sI%c!sF,!sD/f!sD%g!sD9j!sD%k!sD9n!sD%o!sD9r!sD%s!sD9v!sD%w!sD9z!sD%{!sD0!sA%~!sA$!#6&$Q!v</O!zd1!wP+3!sW%4Q15!t8528!sD%9!sD9<!sD%=!sD9@!sD%A!sD2!#6&32H!sO%!#6&9!sa$!#6&%lO2Q7l!y^32OfS!#6&$m!#6&4R!tH$!#6&2!s<$S7nQ7m!#6&$!sj%!#6&%!sD$Q2]Q7n!#6&8S7o!vd1`!u9%aQ17!v$6e!sD%f!sD9i!sD%j!sD9m!sD%!#6,&!sG%!x_+g03;V!sH%q!sf-!tv,p!tv&!#62CR!}d+!tR5!sJ%kfR!#625R!}d+!wo&!#622R!}d+!tk0S7qO2S7rO2S7sO2S7tO2S7!$&u,3F!sa%GQ1;!tb53K!sD%L!sD9!~W%!#6A$!sD5S!sD%T!sD8!ud&W!ud'!#6A,!s:$!#6A%!ud,!#6A3^fR!#6A7S7vO2S7wO2S7xO2fMQ7kQ7oQ7xfI!s1$pQ7wfE!s1$uQ7v!s/$^Q7tg03=1S7y!s7$_Q7sQ!s2&`Q7rg03=MS7zQ1?!&+g$7kQ7aQ7qQ!s:&TO2f0O4!s$%f@!s0'i242HtpB0124i253_H!#|l$5!&A1$n200100001012!s/$00i261H!sK$6i273_H1!s3$7!sX=!sS'83_H!s3%8!sS+1!sS;92_!t4%9!sR=Q1!#G:0B!#86,!&/y/A!&/y6S7{O1S7|!xj3!$%3&cQ!sB$!s@/!$&H%g!s@5!$'e%k!s@5!$,2%o!s@5!$-_%s!s@5!$0<%w!s@4!$1q&{!s@+!s=%!$3[$20!s=&O!#8<>!$4{%!&3?$!uz%}!t42!$6@$29Q!s@4!$7]$2=!s@5!$9h$2A!s@-!#G86!sK$!#8467}O!#80&~O2Q7~Q!}D24bfCO1O2S80!#80/6!#8#-:Q80!#Fw'CO1Q2[Q25!}[%2:!#FsH!tq$aQ17!v<%8!y62!$A:%2fQ!s@4!$B`$2j!s@4!$SZ%!#7h$8!#7d/!$U5&2q!s\&!te2!$B{%vQ19!t^&2O!#e@%!%=D%{Q!s9,!sy&JQ30!s<%!tS-1TQ34!s<4!$L{%38!s@4!#8A'B!#8A5!sZ$@!sZ$!#8=4!sC$D!sw&!zI6!vL%!$H0$!&1{$!uP%3!vn2!$/u%LQ!s@4!$0o%P!s@5!$M2$3T!s@4!#G='B!#G=5!sZ$[!sZ$!#G9:B!#G9?eQ5Ig03=gfB!&=a$84O1g03?I!s7&O6Q5EQ!s<&A1!s<-A!s<'BY!s<-=!s<'DA!s<-9!s<'Em!s<-5!s<'GV!s<-1!s<'I>!s<,4}!s<'Jg!s<-x!s<'LP!s<-t!s<'N8!s<-p!s<'Oa!s<-l!s<'QJ!s<-f!s<'S3!s<-b!s<'T\!s<-^!s<'VF!s<-Z!s<'X4!s<-V!s<'Y^!s<-R!s<'[H!s<-N!s<']!w<-4?!s<'^!tR/;!s<'`E!s<-7!s<'a!w<-42!s<'c!w<-3{!s<'e!w<-3w!s<'ff!s<-!vh+hN!s<-k!s<'j6!s<-e!s<'k_!s<-!vh+mG!s<,1@!s<'no!s<,5Ig040VQ1E!&E:$85O1g0428!s8'!z`&!s=%3`!s=/A!s='5H!s=/=!s='70!s=/9!s='8\!s=/5!s=':E!s=/1!s=';m!s=-4}!s='=V!s=/x!s='??!s=/t!s='@g!s=/p!s='BP!s=/l!s='D9!s=/f!s='Eb!s=/b!s='GK!s=/^!s='I5!s=/Z!s='Jc!s=/V!s='LM!s=/R!s='N7!s=/N!s='O!wM/4!wd+Q!tX0?!s='S6!s=/;!s='T_!s=/7!s='VG!s=/2!s='X!x:/3{!s='YX!s=/w!s='[@!s=/!w6+\h!s=/k!s='^!wM/3e!s='`!wM/3!w6+aa!s=-1@!s='cI!s=-!{<$e0Q1K!&MH$86!sJ$fS!s8'!{<&!s=%h<!s=/A!s='ie!s=/=!s='kN!s=/9!s='m;!s=/5!s='n!sk01!s=&50!sk/4}!s='28!s=/x!s='3b!s=/t!s='5K!s=/p!s='75!s=/l!s='8_!s=/f!s=':I!s=/b!s='<3!s=/^!s='=^!s=/Z!s='?M!s=/V!s='A!uE0R!s='Bc!s=/N!s='D!sk0J!s='F9!s=/!w{'5Gf!s=/?!s='IR!s=/;!s='K!xQ/47!s='L!wd/42!s='NO!s=-3{!s='P!uE/3w!s='Qa!s=/!wM+SJ!s=/k!s='U!vw/3e!s='V]!s=/!wM+XF!s=-1@!s='Yo!s=-5Ig05[WQ1M!#L0$87!sJ$]:!s8'!{S&!s=%^c!s=/A!s='`L!s=/=!s='b5!s=/9!s='cb!s=/5!s='e!sk01!s='g!sk/4}!s='h_!s=/x!s='jI!s=/t!s='l2!s=/p!s='m\!s=/l!s='oF!s=/f!s=&610!s=/b!s='2Z!s=/^!s='4E!s=/Z!s='64!s=/V!s='7!uE0R!s='9J!s=/N!s=';!sk0J!s='<`!s=/!w{'6>M!s=,g06@!wO'6A!u00?!s='CG!s=/;!s='E1!s=/7!s='F!sk02!s='HD!s=-3{!s='Im!s=/w!s='KV!s=/!wf'6M?!s=/k!s='Nh!s=/e!s='PR!s=/!wf+R;!s=-1@!s='Sd!s=/1Q12Q1P!s9'S88Q7|!#Jy%4Q88Q7}!s4&6Q88Q8!#M2&8!s4$2O2Q1:!s1$!#I@,e!&ky%BO1Q1=fAO1O2ei2:2HbpB012:!#Xs$!#X410!#W_4;2H!&<k$;!sRE<2Hw!s2$<!sRE=2Hh!s2$=!sRE>2s!#Zs$>i2?1s!s1$?o").
Qed.

Lemma icore_mode : forall w q m,
  icore w q -> RI.q_mode q <> RI.M_HEAD ->
  icore (IS.wset_s w (IS.iset_mode (IS.w_s w) (RI.m_val m))) (RI.qmode q m).
Proof.
  intros w q m H Hq.
  pose proof (icore_flags w q H) as Hfl. pose proof (icore_codes w q H) as Hcd.
  pose proof (icore_mode_nh w q H Hq) as Hnh.
  unfold RI.qmode.
  apply icore_st; [exact H | exact (icr_mode _ _ m (icore_core w q H)) | ..];
    autorewrite with s5i_mode; try reflexivity.
  - intros _. exact (Hfl Hnh).
  - cbn [RI.set_mode RI.s_tab]. exact Hcd.
Qed.

(** The same, with S5's mode constant ([IS.CHECK], ...) as the arm spells it. *)
Lemma icore_modez : forall w q m z,
  icore w q -> z = RI.m_val m -> RI.q_mode q <> RI.M_HEAD ->
  icore (IS.wset_s w (IS.iset_mode (IS.w_s w) z)) (RI.qmode q m).
Proof. intros w q m z H Ez Hq. subst z. exact (icore_mode w q m H Hq). Qed.

Lemma icore_last : forall w q v,
  icore w q -> icore (IS.wset_s w (IS.iset_last (IS.w_s w) v)) (RI.qset_st q (RI.set_last (RI.q_st q) v)).
Proof.
  intros w q v H.
  pose proof (icore_flags w q H) as Hfl. pose proof (icore_codes w q H) as Hcd.
  apply icore_st; [exact H | exact (icr_last _ _ v (icore_core w q H)) | ..];
    autorewrite with s5i_last; try reflexivity.
  - exact Hfl.
  - cbn [RI.set_last RI.s_tab]. exact Hcd.
Qed.

Lemma icore_length : forall w q v,
  icore w q ->
  icore (IS.wset_s w (IS.iset_length (IS.w_s w) v)) (RI.qset_st q (RI.set_length (RI.q_st q) v)).
Proof.
  intros w q v H.
  pose proof (icore_flags w q H) as Hfl. pose proof (icore_codes w q H) as Hcd.
  apply icore_st; [exact H | exact (icr_length _ _ v (icore_core w q H)) | ..];
    autorewrite with s5i_length; try reflexivity.
  - exact Hfl.
  - cbn [RI.set_length RI.s_tab]. exact Hcd.
Qed.

Lemma icore_fixed : forall w q,
  icore w q ->
  icore (IS.wset_s w (IA.fixedtables (IS.w_s w))) (RI.qset_st q (RI.fixedtables (RI.q_st q))).
Proof.
  ltac2:(KReplay.run1z (kr_t_IArmTypeKit ()) [] "##Xvp%1p%2p'2g06ULg06Veg06XAf1f0O2g06YYf2!s3$3g01CcS10g00Q[S11g00FHS12g00R5S13g06[>S14f2O1O1g06\VS15O3O1g004OS16Q11Q!sV$iMS17Q14f3!sQ%1PiS18O3!sG+o=S19!sG-0N4S1:g00O\S1;O1O3O2pB1000g06]of3f2f1O3!sc$6_TS1<g0242S1=g00>\S1>g06`oS1?!sx%f0O2O1i201ipB1120g06bHf4f3g00BiS1@Q14f4O1O1S1Ag00DJS1BQ!se'S1Cf2g06cj!sM&!s@&g06eMf4f3f2O3O3g00EjS1D!te$2oLS1Eg00HBS1Fg00I`S1Gg00K=S1H!sn&g00LZS1IO2S1JQ!uh$NRS1Kg00O7S1LQ1LQ!uv$!s$$S1MO2S1Ng00PAS1OO2S1PO1Q12!vg%f0g0126S1QQ14f5!s[$3i211zpB0121S1RQ!tl$Q1EQ1NO1Q!s70J!s73!v0&Q1Rg03=MS1S!s@$Q!vJ-TO2Q1Eg03=g!v9+!uD$UO1g03J!s<0O6!sR$40VQ1JQ!uC%VO1g04=!s8+!sJ'e0Q1NQ!uZ%WO1g0528!s8'!sJ&5[WQ1PQ1:Q1K!vG/S1XO2S1Y!s\$h_!sJ$X!s\%1!u7'AO1Q1TO3e!ue%g036dS1ZQ!vn40cWS1[!vn-!vi'\!vG'Z!vi&!s7/J!s73!vi+\Q!vd&[!vd-]O!sL%!vS%BY!vS3ZQ!vF&5H!vF/ZQ!v9%4ie!v9/ZQ!ur&`L!ur5[!ur&]!ur-2lQS1^!ur517fS1_!ur6`!uP'^!ur&!s7/J!s73!ur+`!ur'_!ur-aO!sL%!ur%N8!ur3^!ur'@g!ur/^!ur&55K!ur/^!ur'l2!ur5_!ur&a!xf/5CS1b!xf6fNS1c!ur6d!uP'b!ur&!s7/J!s73!ur+d!ur'c!ur-eO!sL%!ur%DA!ur3b!ur'70!ur/b!xf'kN!ur/b!ur'b5!ur5c!ur&e!xf/LCS1f!ur525NS1g!ur6h!uP'f!ur&!s7/J!s73!ur+h!ur'g!ur-iO!sL%!ur%k_!ur3f!ur'`9!ur/f!xf'V]!ur/f!ur&6PR!ur5g!ur&i!ur/k3S1j!{Z6:_S1k!ur6l!uP'j!ur&!s7/J!s73!ur+l!ur'k!ur-mO!sL%!ur%Oa!ur3j!ur'BP!ur/j!ur'75!ur/j!xf'm\!ur5k!ur&m!ur/iUS1n!ur6=XS1o!ur6p!uP'n!ur&!s7/J!s73!ur+p!ur'o!ur-qO!sL%!ur%QJ!ur3n!ur'D!xf0n!ur'8_!ur/n!ur'oF!ur5o!ur&q!ur/h7S1r!ur6@QS1s!ur6t!uP'r!ur&!s7/J!s73!ur+t!ur's!ur-uO!sL%!ur%S3!ur3r!ur'Eb!ur/r!ur':I!ur/r!{Z'10!ur5s!ur&u!ur%g01D<S1vg01D^S1wO1g02e5S1x!v%&vQ1wO1!sd$!s1%!v3$EkS1y!v3-i221o!v8$2S1z!un$!s_'x!v=&!s<4J!s<8!vG+z!vG$!s@'y!vL-{O2!sQ$!vL%VF!vL3x!vL'I5!vL/x!vL'=^!vL/x!vL'4E!vL2!tJ-!vQ${!vQ$Sg06g1S1|g01OOS1}g0096S1~!#DD'O1S20O!yZ%|Q1}Q1~Q1C!uL$20!#9Y-0jS21!z1,0!wj'3g00SQS22Q1FQ1GQ!#DE$5!uY&S23!#AZ$24!#A>$25!u+%1Q!#H5$S26Q!#H3&Q17Q!sn26!sn+7!sn&8!sn&9!sn+!#HR'f1Q1:!#Ax$3S2:!#H<&!{k%!u?+3eS2;!u?+!tM-f!sr%S2<!t]&21Q29O!s{0=!s{:9^S2>!v<4f0!u\+?!u\,2;!s}&!t;$@Q!s{9Q21!zK&!w4-2>Q25!vZ-AQ16Q2@Q!uc9Q2;!si+!sQ&!uQ/8!uQ1B!si9>!si,!u:28!u:+CQ!sd;1!|I&!u:24!u:-D!tg$C!u:?!si&!sQ&!u:/7!u:1E!u:<J!u:97!u:+FQ!sd;1!~G-!u>23!u>-G!tk$F!u>?!sm-!sU&!uB-!{T%!uF1H!uF<!sq/!uJ1!sn,8O3Q!si3f1!se$!#4=$?I!#4=12;!sA'Em!sA31!sA'I>!sA3>!#4s&28!#4s,2;!s='8\!s=/1!s=';m!s=/>!#D?&fS!#5I,2;!s='m;!s=/1!#5w&0!#Dm-2>!#<9&]:!#5w,2;!s='cb!s=/1!s='g!#EC/!#52+!#6K%!xP$!#4U/!#Sr$5!#6>$IO!#44-Q19Q!s9%!x6'!wH'ef0!sF$<Q1=Q1>Q!#TK$!x6$!#U4&!#U/$S2JeQ2JeOBi233HcdpB2123i243Hfl!s3$4i251H!xB$5i261q!s1$6i271w!s1$7o").
Qed.
