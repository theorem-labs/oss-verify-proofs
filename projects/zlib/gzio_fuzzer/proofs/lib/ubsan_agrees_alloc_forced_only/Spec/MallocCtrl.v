(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MallocCtrl.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MallocCtrl () := KReplay.lz_vm "#%IgI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$5lhead00C!t%u4aptr!u%v6mstate!u&x1M!s{o:!s{%Ctrl5KREL0!t'z4BRELI47Corelib4Init5Logic2eq!vFx5stripC!tA78eq_ind_!xip5STree5strel00!ykv2ev00!va,7Numbers7BinNums1Z!sD/!ud$9Datatypes4pro!|Qr!xK/prun!x1wqueue!uK=bool!yRx8optr_eqb!t&v6m_next!t$v<get_meta_recK!vT;6option02!uRyprevI!tJC!wzxget_head!t&wupd!vx$!t&v:m_set!vV$!wzD1!tN}next!#4cu4meta!x^ys!x^&K!#7kxe02K!#7kx6!s~v<undef_reason01K!#8u>2!sD=8positive!sKI3!#BrvoptrK!#>h:1K!#8\@1!#;%y>strip_!~fw!t4-B!#7h-_!tA$!ufB2!{dzl!#8np!t$&eruns!#?k{sel!xl~ip_s!#9Xu!t4/!#:`&!xh%!vF{KREL!#76vam_carveC:!u-x3CPS<am_take_ctrl!u:v7!t-&!t%wupd_ctx!#<Rwctx!#<Rw>set_avail!#A4z4aad!#C8wAREA_HDR!t&vD!v41_coun!#IFv6NSLOTS!t$v9!u8$reasC35stdpp4base6inser!#D5warea00I!t<'gma!s'%00!tP'9decidable;prod_eq_dec!#RN=N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'!w{$able>!t<$!s5+!sG5;N!sD@Z!sD58fin_maps:map_!vs%C!uq/Bgmap_partial_alterK!w;{!#JRv8c_secre!{\w3ctx!s}vBs!#B9&area_tai!#97v@c!t2~!t2&!#4,2!}~%!t6uI!t66!#5B%56Stdlib6ZArith6BinInt1Z3su!#Y%vGc!tV:!#4k/lookup!|v0;!|v$!s?&!tfu7s!wC|7a_check!}swa_nslots!#P3?1!}:~!}:&!#ZKy6a!#_G$!xw&!#Y2%;from_!s2%C!#Mj:2i!#IRz=!#PN+!#56q!t3-9ctx!#JZ~l?!#Lv+!{_t!vK0!t,%!uBu!#A6&try!#3Y$!#Ks};ta_fin!#Krz6!t,%!u7~Cactivate_group!u?{>!t51!~pxctive!~U<4negb!#:s<!#lvx7m!z@&!t%xfree!#6[v7dequeue!#F,u!#}~%!#`p=prod!#izxset_!y;Cand!xvw9mask_upto!uOwm_last_idx!t+yfreeable!|L<4lan!zGw5m_mem!t#v@!#5C$!x|%_idx!#A]=N!#k0A!#j>vDset_!tr3!#4k<lt!#50=!#Yrx9span_loo!#i3<3nat!#my-!sE7!~Gw4UNIT!v-=mu!#75v:size_clas!#JHv;m_size!t,{=decay_bounces!#rsF1!#u5~ason!|eq!#A',C!#F]$!uh0!t9z@!#Gp,!#9n$!t6yJ!t6,!#3:3!t@yF!t63!#KX~l<!t6&!t2~!#Nz&!#A0%!$8By!$>'x;!sD%!#H#z8full_lay!t&wlay_non!#sV~<ag_tail!#sV|!t-%!u9~>free!#nF%!u;y9!t0+!u=~?!sL%!u>~c:!t1,!#>@<div!#?]vPGSZ!s~v>small_cnt_pi!#acw5usag!#{Vv9halve_big!xYw!t'%eve!$E,v7med_c!#i}>le!#P8v;is!#?|$ing!#N-<!ukz8step_seq!{,waccount!#BR%!#T1;3or!vvxround_up_p!zKw2IB!$>Gy!$HQv7PROT_RW!w-wMAP_PRIVATE!z`wMAP_ANON!z`wmmap_answer_o!#6gv;live_ranges!#MW~ason04!u7v6is_err!#7tvnew_region!#bUvrkind!#ZIw@set_!yP$counte!v;w3u3!~ew>c!u/~!u/$<!$PF$maplen!#:m;6shift!tNw=size_to!#Z7|nest_layou!$/Nv7slot_of!$]u<list00!#<<<fst!sC=sn!#{Qz!#XI%!~3,!$e:76!$e:$!tRzA!tR'!whx!#V:/!wl%!#WG~lA!#92,!t7~rl;usag!#Yc~!$MA+!#EDu!t4-D!t4%!#EN1!wdz!#I,,!$$`{7lh!{4$!t%wdecod!#8Rw7mapinfo!#VW}4D!$Qex:fre!$$@|8m!#;_&!u0vrecord!#O2y9del_slot!#<Av:get!|Q$de!u1{!x@{9set_!#YCs!#<E4!xKy!t6-!$7j%!xUx!t59!wYt!t55!wc,!#48yTOP4C!#48x;m!sE%cor!u5~PF!t5&!#bQ%tr!#jT{A!t84!xk{!sH%!#hC~>size_overflows!$sr{!$%cv>MMAP_THRESHOLD!#5kvadd!#8{{9put!#7u{;!#Qt$!$;mz!t,&!$=wz?!t,%!$+f~>!v?,able!t0}!$:>}9!#WI%!$8vw9hdr_havoc!#gDy!#]hwmun!#d8~!{b$drop!#`~u!$z</1!$~`73and01I!sA<!%:_z!#?l%!#5dw!t55!#5nw!#RO-!#CA%!x5,!y<v6lh_hdr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope stree_scope.

Section ORACLE.
Context {O : Type}.
Variable pans : O -> aptr -> Z -> Z -> Z.
Variable pupd : O -> ev -> Z -> O.

Definition psel (o : O) (e : ev) : option Z :=
  match e with EPeek p c h => Some (pans o p c h) | _ => None end.
Definition prun {R} (o : O) (t : M R) : M (O * R) := eruns psel pupd o t.

Definition KREL {X R1 R2} (RR : O * R1 -> R2 -> Prop)
  (k1 : mstate -> X -> M R1) (k2 : mstate -> X -> M R2) : Prop :=
  forall o st cst x, cst = strip st -> strel RR (prun o (k1 st x)) (k2 cst x).
Definition KREL0 {R1 R2} (RR : O * R1 -> R2 -> Prop)
  (k1 : mstate -> M R1) (k2 : mstate -> M R2) : Prop :=
  forall o st cst, cst = strip st -> strel RR (prun o (k1 st)) (k2 cst).
Definition BREL {R1 R2} (RR : O * R1 -> R2 -> Prop) (b1 : M R1) (b2 : M R2) : Prop :=
  forall o, strel RR (prun o b1) b2.
End ORACLE.
Arguments psel {O} pans o e.
Arguments prun {O} pans pupd {R} o t.
Arguments KREL {O} pans pupd {X R1 R2} RR k1 k2.
Arguments KREL0 {O} pans pupd {R1 R2} RR k1 k2.
Arguments BREL {O} pans pupd {R1 R2} RR b1 b2.

Lemma strip_strip st : strip (strip st) = strip st.
Proof. reflexivity. Qed.

Lemma strip_wr8 p v st : strip (wr8 p v st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_wr16 p v st : strip (wr16 p v st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_wr32 p v st : strip (wr32 p v st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_havoc p n st : strip (havoc p n st) = strip st.
Proof. unfold havoc. destruct (n <=? 0); reflexivity. Qed.
Lemma strip_set_tick t st : strip (set_tick t st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_zero_hdrs p size i cnt st : strip (zero_hdrs p size i cnt st) = strip st.
Proof. revert i st; induction cnt; intros; simpl; auto. rewrite IHcnt. reflexivity. Qed.
Lemma strip_set_size p e n b st : strip (set_size p e n b st) = strip st.
Proof. unfold set_size. destruct (5 <=? _); destruct (negb _); reflexivity. Qed.
Lemma strip_enframe_at st g idx n off :
  strip (fst (enframe_at st g idx n off)) = strip st.
Proof.
  unfold enframe_at. destruct (negb (off =? 0)); cbn -[set_size wr8 wr16 strip]; rewrite strip_set_size; reflexivity.
Qed.
Lemma strip_hdr_havoc b st : strip (hdr_havoc b st) = strip st.
Proof. reflexivity. Qed.
Lemma strip_nest_layout st g idx j size cnt : strip (nest_layout st g idx j size cnt) = strip st.
Proof.
  unfold nest_layout. destruct (enframe_at st g idx _ 0) as [st1 p] eqn:E.
  rewrite strip_zero_hdrs, strip_wr8. pose proof (strip_enframe_at st g idx (UNIT * size_class j - IB) 0) as H.
  rewrite E in H. exact H.
Qed.

Lemma ctx_strip st : ctx (strip st) = ctx st. Proof. reflexivity. Qed.
Lemma s_ctx_strip st : s_ctx (strip st) = s_ctx st. Proof. reflexivity. Qed.
Lemma s_regions_strip st : s_regions (strip st) = s_regions st. Proof. reflexivity. Qed.
Lemma s_metas_strip st : s_metas (strip st) = s_metas st. Proof. reflexivity. Qed.
Lemma s_areas_strip st : s_areas (strip st) = s_areas st. Proof. reflexivity. Qed.
Lemma s_groups_strip st : s_groups (strip st) = s_groups st. Proof. reflexivity. Qed.
Lemma s_slots_strip st : s_slots (strip st) = s_slots st. Proof. reflexivity. Qed.
Lemma s_next_rid_strip st : s_next_rid (strip st) = s_next_rid st. Proof. reflexivity. Qed.
Lemma s_secret_strip st : s_secret (strip st) = s_secret st. Proof. reflexivity. Qed.
Lemma s_reserved_strip st : s_reserved (strip st) = s_reserved st. Proof. reflexivity. Qed.
Lemma active_strip st sc : active (strip st) sc = active st sc. Proof. reflexivity. Qed.
Lemma usage_strip st sc : usage (strip st) sc = usage st sc. Proof. reflexivity. Qed.
Lemma unmap_seq_strip st i : unmap_seq (strip st) i = unmap_seq st i. Proof. reflexivity. Qed.
Lemma bounces_strip st i : bounces (strip st) i = bounces st i. Proof. reflexivity. Qed.
Lemma get_meta_rec_strip st m : get_meta_rec (strip st) m = get_meta_rec st m. Proof. reflexivity. Qed.
Lemma get_group_strip st g : get_group (strip st) g = get_group st g. Proof. reflexivity. Qed.
Lemma group_active_idx_strip st g : group_active_idx (strip st) g = group_active_idx st g. Proof. reflexivity. Qed.
Lemma get_region_strip st r : get_region (strip st) r = get_region st r. Proof. reflexivity. Qed.
Lemma conc_strip st p : conc (strip st) p = conc st p. Proof. reflexivity. Qed.
Lemma live_ranges_strip st : live_ranges (strip st) = live_ranges st. Proof. reflexivity. Qed.
Lemma brk_pages_ok_strip st lo len : brk_pages_ok (strip st) lo len = brk_pages_ok st lo len. Proof. reflexivity. Qed.
Lemma get_head_strip st h : get_head (strip st) h = get_head st h. Proof. destruct h; reflexivity. Qed.
Lemma is_bouncing_strip sc st : is_bouncing sc (strip st) = is_bouncing sc st. Proof. reflexivity. Qed.
Lemma okay_to_free_strip st g : okay_to_free (strip st) g = okay_to_free st g. Proof. reflexivity. Qed.
Lemma slot_of_strip st g i : slot_of (strip st) g i = slot_of st g i. Proof. reflexivity. Qed.

Lemma strip_upd_ctx f st : upd_ctx f (strip st) = strip (upd_ctx f st). Proof. reflexivity. Qed.
Lemma strip_upd_meta m f st : upd_meta m f (strip st) = strip (upd_meta m f st). Proof. reflexivity. Qed.
Lemma strip_put_meta m r st : put_meta m r (strip st) = strip (put_meta m r st). Proof. reflexivity. Qed.
Lemma strip_set_active sc v st : set_active sc v (strip st) = strip (set_active sc v st). Proof. reflexivity. Qed.
Lemma strip_set_head h v st : set_head h v (strip st) = strip (set_head h v st). Proof. destruct h; reflexivity. Qed.
Lemma strip_set_usage sc v st : set_usage sc v (strip st) = strip (set_usage sc v st). Proof. reflexivity. Qed.
Lemma strip_set_bounce i v st : set_bounce i v (strip st) = strip (set_bounce i v st). Proof. reflexivity. Qed.
Lemma strip_set_areas a st : set_areas a (strip st) = strip (set_areas a st). Proof. reflexivity. Qed.
Lemma strip_put_group g m ai st : put_group g m ai (strip st) = strip (put_group g m ai st). Proof. reflexivity. Qed.
Lemma strip_set_group_active_idx g ai st : set_group_active_idx g ai (strip st) = strip (set_group_active_idx g ai st).
Proof. unfold set_group_active_idx. rewrite get_group_strip. destruct (get_group st g); reflexivity. Qed.
Lemma strip_del_group g st : del_group g (strip st) = strip (del_group g st). Proof. reflexivity. Qed.
Lemma strip_add_slots m p s c st : add_slots m p s c (strip st) = strip (add_slots m p s c st). Proof. reflexivity. Qed.
Lemma strip_del_slots p s c st : del_slots p s c (strip st) = strip (del_slots p s c st). Proof. reflexivity. Qed.
Lemma strip_drop_region rid st : drop_region rid (strip st) = strip (drop_region rid st).
Proof. unfold drop_region, strip; cbn. rewrite delete_empty. reflexivity. Qed.
Lemma strip_new_region k b l st :
  new_region k b l (strip st) = (strip (fst (new_region k b l st)), snd (new_region k b l st)).
Proof. reflexivity. Qed.
Lemma strip_upd_region rid f st : upd_region rid f (strip st) = strip (upd_region rid f st).
Proof. unfold upd_region. rewrite get_region_strip. destruct (get_region st rid); reflexivity. Qed.
Lemma strip_step_seq st : step_seq (strip st) = strip (step_seq st).
Proof. unfold step_seq. rewrite ctx_strip. destruct (c_seq (ctx st) =? 255); reflexivity. Qed.
Lemma strip_record_seq sc st : record_seq sc (strip st) = strip (record_seq sc st).
Proof. unfold record_seq. destruct (sc_in_seq_range sc); reflexivity. Qed.
Lemma strip_account_bounce sc st : account_bounce sc (strip st) = strip (account_bounce sc st).
Proof. unfold account_bounce. rewrite !unmap_seq_strip, !bounces_strip, !ctx_strip.
  destruct (sc_in_seq_range sc); [|reflexivity]. destruct (negb _ && _); [|reflexivity]. destruct (_ <? 100); reflexivity. Qed.
Lemma strip_decay_bounces sc st : decay_bounces sc (strip st) = strip (decay_bounces sc st).
Proof. unfold decay_bounces. rewrite !bounces_strip. destruct (_ && _); reflexivity. Qed.
Lemma strip_dequeue h m st : dequeue h m (strip st) = strip (dequeue h m st).
Proof.
  unfold dequeue. rewrite !get_meta_rec_strip.
  destruct (negb _); [|rewrite strip_set_head; reflexivity].
  destruct (m_prev _); destruct (m_next _); rewrite ?strip_upd_meta, ?get_head_strip;
  destruct (optr_eqb _ _); rewrite ?strip_set_head, ?strip_upd_meta; reflexivity.
Qed.

Hint Rewrite ctx_strip s_ctx_strip s_regions_strip s_metas_strip s_areas_strip s_groups_strip s_slots_strip
  s_next_rid_strip s_secret_strip s_reserved_strip active_strip usage_strip unmap_seq_strip bounces_strip
  get_meta_rec_strip get_group_strip group_active_idx_strip get_region_strip conc_strip live_ranges_strip brk_pages_ok_strip
  get_head_strip is_bouncing_strip okay_to_free_strip slot_of_strip
  strip_upd_ctx strip_upd_meta strip_put_meta strip_set_active strip_set_head strip_set_usage strip_set_bounce
  strip_set_areas strip_put_group strip_set_group_active_idx strip_del_group strip_add_slots strip_del_slots
  strip_drop_region strip_new_region strip_upd_region strip_step_seq strip_record_seq strip_account_bounce
  strip_decay_bounces strip_dequeue
  strip_strip strip_wr8 strip_wr16 strip_wr32 strip_havoc strip_set_tick strip_zero_hdrs strip_set_size strip_nest_layout strip_hdr_havoc
  : strip_rw.

Hint Rewrite <- strip_upd_ctx strip_upd_meta strip_put_meta strip_set_active strip_set_head strip_set_usage strip_set_bounce
  strip_set_areas strip_put_group strip_set_group_active_idx strip_del_group strip_add_slots strip_del_slots
  strip_drop_region strip_upd_region strip_step_seq strip_record_seq strip_account_bounce
  strip_decay_bounces strip_dequeue : strip_in.
Hint Rewrite strip_strip strip_wr8 strip_wr16 strip_wr32 strip_havoc strip_set_tick strip_zero_hdrs strip_set_size
  strip_nest_layout strip_enframe_at strip_hdr_havoc : strip_in.

Ltac csimp := cbn -[strip
     ctx active usage unmap_seq bounces get_meta_rec get_group group_active_idx get_region conc oconc
                   live_ranges brk_pages_ok get_head is_bouncing okay_to_free slot_of get_shadow
                   s_ctx s_regions s_shadow s_metas s_areas s_groups s_slots s_next_rid s_tick s_secret s_reserved
       upd_ctx set_active set_head set_usage set_bounce put_meta upd_meta put_group set_group_active_idx
                   set_areas set_metas set_groups set_slots set_regions set_shadow set_next_rid set_tick
                   new_region drop_region del_group add_slots del_slots upd_region upd_shadow wr8 wr16 wr32 havoc hdr_havoc
                   step_seq record_seq account_bounce decay_bounces dequeue nest_layout enframe_at set_size zero_hdrs
     am_take am_carve am_finish am_after_brk alloc_meta ta_fin try_avail ag_tail alloc_group alloc_slot
                   malloc_small_ctrl malloc_core
                   nontrivial_free free_group free_tail free_hdr queue free_meta activate_group
                   enframe_read_off enframe_full get_meta get_nominal_size rd8 rd16 rd32
                   size_to_class size_class small_cnt_pick small_cnt halve_even halve_big med_cnt span_loop
                   mask_upto lowbit ctz32 bit u32 round_up_pg fold_off get_stride area_of
                   mmap_answer_ok brk0_answer_ok brk_answer_ok mmap_fixed_answer_ok munmap_answer_ok
                   mprotect_answer_ok peek_answer_ok is_err size_overflows
                   Z.add Z.sub Z.mul Z.div Z.modulo Z.eqb Z.leb Z.ltb Z.land Z.lor Z.ldiff Z.lxor Z.shiftl Z.shiftr
                   Z.pow Z.even Z.testbit Z.to_nat Z.iter N.succ N.eqb lookup insert delete empty map_to_list fmap].

Global Set Keyed Unification.
Ltac srw := autorewrite with strip_rw.

Ltac strip_in1 :=
  first
  [ rewrite strip_nest_layout | rewrite strip_hdr_havoc | rewrite strip_enframe_at | rewrite strip_zero_hdrs | rewrite strip_set_size
  | rewrite strip_havoc | rewrite strip_wr32 | rewrite strip_wr16 | rewrite strip_wr8 | rewrite strip_set_tick
  | rewrite strip_strip
  | rewrite <- strip_dequeue | rewrite <- strip_step_seq | rewrite <- strip_record_seq
  | rewrite <- strip_account_bounce | rewrite <- strip_decay_bounces | rewrite <- strip_drop_region
  | rewrite <- strip_del_slots | rewrite <- strip_add_slots | rewrite <- strip_del_group
  | rewrite <- strip_set_group_active_idx | rewrite <- strip_put_group | rewrite <- strip_upd_region
  | rewrite <- strip_set_head | rewrite <- strip_set_active | rewrite <- strip_set_usage | rewrite <- strip_set_bounce
  | rewrite <- strip_upd_meta | rewrite <- strip_put_meta | rewrite <- strip_set_areas | rewrite <- strip_upd_ctx ].
Ltac solve_eq := repeat strip_in1; reflexivity.

Ltac use_hyp :=
  match goal with
  | H : _ |- strel _ _ _ =>
      with_strategy opaque [am_take am_carve am_finish am_after_brk alloc_meta ta_fin try_avail ag_tail
                            alloc_group alloc_slot malloc_small_ctrl malloc_core
                            nontrivial_free free_group free_tail free_hdr queue free_meta activate_group
                            enframe_read_off enframe_full]
        (eapply H); (try assumption); (try solve_eq)
  end.

Ltac not_numeric T :=
  lazymatch T with Z => fail | bool => fail | N => fail | nat => fail | (Z * Z)%type => fail | _ => idtac end.
Ltac scrut x :=
  match x with
  | context [if ?c then ?a else _] => let T := type of a in not_numeric T; scrut c
  | context [match ?y with _ => _ end] => let T := type of y in (lazymatch T with bool => fail | _ => idtac end); scrut y
  | _ => destruct x eqn:?
  end.
Ltac sync1 :=
  first
  [ lazymatch goal with
    | |- strel _ _ _ => fail
    | |- _ = _ => solve_eq
    | |- _ => progress (hnf; intros);
              try match goal with H : ?c = strip _ |- _ => is_var c; subst c end
    end
  | lazymatch goal with
    | |- strel _ (SRet _) (SRet _) => constructor
    | |- strel _ (SVis _ _) (SVis _ _) => constructor; intros ?
    | |- strel _ (eruns _ _ _ (if ?c then _ else _)) _ => scrut c
    | |- strel _ (eruns _ _ _ (match ?x with _ => _ end)) _ => scrut x
    | |- strel _ (prun _ _ _ (if ?c then _ else _)) _ => scrut c
    | |- strel _ (prun _ _ _ (match ?x with _ => _ end)) _ => scrut x
    | |- strel _ _ _ => use_hyp
    end
  | match goal with |- ?g => scrut g end ].
Ltac sync := csimp; srw; repeat (sync1; csimp; srw).

#[local] Hint Rewrite get_meta_rec_strip strip_decay_bounces strip_upd_meta strip_upd_ctx strip_set_active active_strip ctx_strip group_active_idx_strip strip_strip usage_strip strip_set_group_active_idx strip_del_slots strip_del_group strip_new_region strip_step_seq strip_dequeue conc_strip brk_pages_ok_strip strip_set_areas s_areas_strip live_ranges_strip strip_upd_region strip_set_usage strip_record_seq strip_put_group strip_drop_region strip_add_slots strip_set_head strip_account_bounce slot_of_strip s_slots_strip s_secret_strip okay_to_free_strip is_bouncing_strip get_head_strip : strip_rw5.

Module SRWCHK.
  Import Ltac2.

  Ltac2 table () : (constr * (unit -> unit)) list := [
    (constr:(@get_meta_rec), (fun () => ltac1:(rewrite get_meta_rec_strip)));
    (constr:(@decay_bounces), (fun () => ltac1:(rewrite strip_decay_bounces)));
    (constr:(@upd_meta), (fun () => ltac1:(rewrite strip_upd_meta)));
    (constr:(@upd_ctx), (fun () => ltac1:(rewrite strip_upd_ctx)));
    (constr:(@set_active), (fun () => ltac1:(rewrite strip_set_active)));
    (constr:(@active), (fun () => ltac1:(rewrite active_strip)));
    (constr:(@ctx), (fun () => ltac1:(rewrite ctx_strip)));
    (constr:(@group_active_idx), (fun () => ltac1:(rewrite group_active_idx_strip)));
    (constr:(@strip), (fun () => ltac1:(rewrite strip_strip)));
    (constr:(@usage), (fun () => ltac1:(rewrite usage_strip)));
    (constr:(@set_group_active_idx), (fun () => ltac1:(rewrite strip_set_group_active_idx)));
    (constr:(@del_slots), (fun () => ltac1:(rewrite strip_del_slots)));
    (constr:(@del_group), (fun () => ltac1:(rewrite strip_del_group)));
    (constr:(@new_region), (fun () => ltac1:(rewrite strip_new_region)));
    (constr:(@step_seq), (fun () => ltac1:(rewrite strip_step_seq)));
    (constr:(@dequeue), (fun () => ltac1:(rewrite strip_dequeue)));
    (constr:(@conc), (fun () => ltac1:(rewrite conc_strip)));
    (constr:(@brk_pages_ok), (fun () => ltac1:(rewrite brk_pages_ok_strip)));
    (constr:(@set_areas), (fun () => ltac1:(rewrite strip_set_areas)));
    (constr:(@s_areas), (fun () => ltac1:(rewrite s_areas_strip)));
    (constr:(@live_ranges), (fun () => ltac1:(rewrite live_ranges_strip)));
    (constr:(@upd_region), (fun () => ltac1:(rewrite strip_upd_region)));
    (constr:(@set_usage), (fun () => ltac1:(rewrite strip_set_usage)));
    (constr:(@record_seq), (fun () => ltac1:(rewrite strip_record_seq)));
    (constr:(@put_group), (fun () => ltac1:(rewrite strip_put_group)));
    (constr:(@drop_region), (fun () => ltac1:(rewrite strip_drop_region)));
    (constr:(@add_slots), (fun () => ltac1:(rewrite strip_add_slots)));
    (constr:(@set_head), (fun () => ltac1:(rewrite strip_set_head)));
    (constr:(@account_bounce), (fun () => ltac1:(rewrite strip_account_bounce)));
    (constr:(@slot_of), (fun () => ltac1:(rewrite slot_of_strip)));
    (constr:(@s_slots), (fun () => ltac1:(rewrite s_slots_strip)));
    (constr:(@s_secret), (fun () => ltac1:(rewrite s_secret_strip)));
    (constr:(@okay_to_free), (fun () => ltac1:(rewrite okay_to_free_strip)));
    (constr:(@is_bouncing), (fun () => ltac1:(rewrite is_bouncing_strip)));
    (constr:(@get_head), (fun () => ltac1:(rewrite get_head_strip))) ].
  Ltac2 heads () : constr list := List.map (fun p => match p with (h, _) => h end) (table ()).
  Ltac2 is_strip_app (sc : constr) (a : constr) : bool :=
    match Constr.Unsafe.kind a with
    | Constr.Unsafe.App g _ => Constr.equal g sc
    | _ => false
    end.
  Ltac2 rec first_in (f : constr -> constr option) (args : constr array) (k : int) : constr option :=
    if Int.ge k (Array.length args) then None
    else match f (Array.get args k) with Some h => Some h | None => first_in f args (Int.add k 1) end.

  Ltac2 rec first_head (hs : constr list) (sc : constr) (c : constr) : constr option :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f args =>
        if (if Array.exist (is_strip_app sc) args
            then (if List.exist (fun h => Constr.equal f h) hs then Constr.Unsafe.is_closed c else false)
            else false)
        then Some f
        else (match first_head hs sc f with Some h => Some h | None => first_in (first_head hs sc) args 0 end)
    | Constr.Unsafe.Lambda _ body => first_head hs sc body
    | Constr.Unsafe.Prod b body =>
        (match first_head hs sc (Constr.Binder.type b) with Some h => Some h | None => first_head hs sc body end)
    | Constr.Unsafe.LetIn _ v body => (match first_head hs sc v with Some h => Some h | None => first_head hs sc body end)
    | Constr.Unsafe.Case _ _ _ scrut brs =>
        (match first_head hs sc scrut with Some h => Some h | None => first_in (first_head hs sc) brs 0 end)
    | Constr.Unsafe.Cast c' _ _ => first_head hs sc c'
    | _ => None
    end.
  Ltac2 check (b : constr) : unit :=
    match first_head (heads ()) constr:(@strip) b with Some _ => () | None => Control.zero (Tactic_failure None) end.

  Ltac2 ctrl_side () : constr :=
    match Constr.Unsafe.kind (Control.goal ()) with
    | Constr.Unsafe.App _ args => Array.get args (Int.sub (Array.length args) 1)
    | _ => Control.zero (Tactic_failure None)
    end.
  Ltac2 rec loop (n : int) : unit :=
    if Int.le n 0 then Control.zero (Tactic_failure None) else
    let tbl := table () in
    match first_head (heads ()) constr:(@strip) (ctrl_side ()) with
    | None => ()
    | Some h =>
        let t := List.find (fun p => match p with (h', _) => Constr.equal h' h end) tbl in
        (match t with (_, run) => run () end); loop (Int.sub n 1)
    end.
End SRWCHK.
Local Ltac srw_redex b := let f := ltac2:(x |- SRWCHK.check (Option.get (Ltac1.to_constr x))) in f b.

Local Ltac srw_tgt := ltac2:(SRWCHK.loop 200).
Local Ltac srw ::= lazymatch goal with
  | |- strel ?RR ?A ?B =>
      tryif srw_redex B then (let a := fresh "FULL__" in set (a := A); first [ srw_tgt | autorewrite with strip_rw5 ]; unfold a; clear a) else idtac
  | |- _ => autorewrite with strip_rw5
  end.

Local Ltac solve_eq ::= first [ solve [ reflexivity ] | repeat strip_in1; reflexivity ].
Local Ltac use_cand T :=
  lazymatch T with
  | forall _, _ => idtac
  | @KREL _ _ _ _ _ _ _ _ _ => idtac
  | @KREL0 _ _ _ _ _ _ _ _ => idtac
  | @BREL _ _ _ _ _ _ _ _ => idtac
  | _ => fail
  end.
Local Ltac use_hyp ::=
  match goal with
  | H : ?T |- strel _ _ _ =>
      use_cand T;
      with_strategy opaque [am_take am_carve am_finish am_after_brk alloc_meta ta_fin try_avail ag_tail
                            alloc_group alloc_slot malloc_small_ctrl malloc_core
                            nontrivial_free free_group free_tail free_hdr queue free_meta activate_group
                            enframe_read_off enframe_full]
        (eapply H); (try assumption); (try solve_eq)
  end.

Section CPS.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Context {R1 R2 : Type} (RR : O * R1 -> R2 -> Prop).
Local Notation KREL := (KREL pans pupd).
Local Notation KREL0 := (KREL0 pans pupd).
Local Notation BREL := (BREL pans pupd).
Local Notation prun := (prun pans pupd).

Lemma queue_ctrl h m k1 k2 b1 b2 :
  KREL0 RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (queue h m st k1 b1)) (queue h m cst k2 b2).
Proof. ltac2:(KReplay.run1z (kr_t_MallocCtrl ()) [] "#$ANp%1p%2p'2g0000g001KS10g002cS11g004?S12p,2R1O1pB1000Q11Q!s9%2!s9,!sI'!s@,g005Tp,1Op,4pansp,4pupd!sN$!sI$p,2RRf3f2O8g0071!sRE2f1O8p,1O!tQ$1g008MS13Q11f0g008gS14f1O1O3g00:@S15!sO$4f2O!sV&:^S16g00<8S17g00=PS18g00=n!tL%2R1O2S19!tC,g00>NS1:!tl:f4g00?jS1;!s5%<f;f3f:f8O6O6Q!s<%2!s<$0f9f7O6O7i203cstpB0120Q!t$=3g00ACS1<!v|,g00AcS1=g00C?S1>g00DYS1?f2f:O2S1@!sI$F9S1AQ10O1O2Q!se/Q!s`$F[S1BQ1@O1Q!sM+g00H5S1CQ10!t<0HWS1Df2f;O2f:g00J3S1E!w3$KOS1Fg00LmS1GQ10f;O2S1HO1S1IQ!so&1Q1BQ1?f3f0O!wI$!sa%MOS1JQ!s\%<O2S1KO1S1LQ1Ef<g00NmS1MQ1F!sc&5f2!sc%!sY'2O2S1Nf0O2S1OO2i211r!vk$1f4O3O3Q1Ef;Q!si/4f1!si11O2!sf%PO2!sa&3O3i225hprevi232pvn10112200021012300O3O1f9g00PGS1Qf;!st&!wA$RQ1Ef:!tE'H!t:$H!un$!t0&S1Sf2O3O3O1i241xi254head!t5%4!t5$1125!}<$QcS1TQ17Q18!wS$g00S=S1Ug00TUS1Vg00V7S1Wg00VUg00W:S1XO1!s$%S1YQ18f8pB0000O5i261cn0112600020100Q!t+0Q1UQ1VQ1WQ!sk'S1Z!si0!sd1O6S1[Q12Q19O1S1\Q15!uo$?f3!xu%]!s5$6!t1%Q!|]/f1!zP,!wY$=Q1>f0!zJ/!sG5B!sG3!zf-!sJ$DQ14f4O1f=O2f;!y~$!wM$!we$=O2S1^O1!zT2Q14f5O1!zY-!y6,>O2S1_!s=%>!ya/Q14f7O1!zQ'O!xK'Q14f6O1!z='=!sZ36O1!zB'P!sZ/5O1O3!z#9S1`f:Q1Qf=Q1K!|&$!s{'^!tw$^!ys/!uv&!yu%S1a!yk5!x`02Q!y9%9!xN'S1b!y7>2Q!x}%!sU-!yf2O7i271m!t[$7Q15g00W_S1dQ1Df3!~C%eQ1d!y&N!}n%!s`$f!xk/S1g!y76Q!sK3h!y;3f0Q1`Q!v89!ur4!uT681o!uT$8Q!#9L&!#3n/K!wZ$K!~O1if3O3S1jO1S1k!s[$!uuH!uW3h!{W6f4!{>%lQ!y=/f!yP$!uYY!x&+!uT'Qf<Q1HQ1j!yj%m!u7p!u-%f0!t|c!yA%]!xk1nQ1<g00Y7S1oQ1<!#89$pQ13!tf$gf0O!s0%!s+%!z+'6!~U%q!sr/!sQ%!uk7!#=O=8!#<c/!v</1!zn,?f7f?!~p%!u/,rQ!#<q1Q1Df7f@O2S1sf?!#5/1!s=$tO1S1u!#<`28!#5,7AO2S1vO1S1wQ1EfA!#;k/:!#5'3f9!#4~&@!sP09!#4y3f8!#4t:f>Q1Qf@!tO&?O2S1xQ1Ef?!sx't!tm$t!|G/f7O!|F$y!y39!#:X0YQ18f=!#:F8!sR3Z!sR>O6!zs0!{:4r!{&5sf>!w#&u!#9R58!#9R1!w95Q14f:!#9C99!#9C+@!sZ39!#9C98!#9C<f=!~1$yO1!vrD!#8j&<!vrF!#8g&!sR:O7i294HeqbpB1129f1!}&35f=!{j3zg00YQS1{O3!|:'!}I0S1|!si$!~-+r!~-5!ze&A!t&1!~'X;!~'4!}X5:fCO2S1}fB!}X2!s=$~O1S20!}X3;!}X8DO2S21O1S22Q1EfD!}-0=!}X5<!y;'C!sP0<!}X5;!y1<AQ1QfC!tO&BO2S2!sx$B!sx'~!tm$~!}X0:!}X$24!}XL@!}+L!|t3}fA!vC%!vb4Q14f;!|t1!vU6Q14f=!|t:<!|t,C!sZ3<!|t:;!|t>@Q14Q24!|tN?!|H=:5Heqb0!|I$:!|I0!#81%@!|I225Q!|D%Df9!x7%6Q1dQ1oQ1df0O2S27!sk$dQ1}!{r%!vm%!s9%Df<fE!|3Z>!{|3f1fE!{r2FO2S28O1S29!{r3>!{r8GO2S2:O1S2;Q1EfG!{H0@!{r5?!x9'F!sP0?!{r5>!x/<DQ1Qf!u$'EO2S2<Q1EfE!sx&28Q1JQ28!{r0=!{r%=!xb7O6!#E^3!t3$!zj$9!{66>!{62!uq5Q14f@!{6:?!{6,F!sZ3?!{6:>!{6>C!{6$=!{69O7i2;5Heqo!zb%;f1!ye0=fFO2!vi&!z<$>O3!yZ>?!yH%1Q!y671!v1@f@f3O2O1S2?!yU,3O2S2@!tH%A!#Hb'2Bf?O3S2C!yA92O2S2DO1S2E!yq/!yG<O6S2FQ!#R`'2!#4$$!#GK8fFQ1Ef3!{x,HO2S2GO1S2H!uh/!#RK$!{q0I!uT%IQ1EfI!u%+!#]m$!sJ'5!#Wz$!xI/A!x},H!s\,1!s\/4!#XX%2J!s_/@!y&=!#JG42CO1S2K!#J==!up'!u^/2!#FL%2If1O3f0!t<AfBf@Q1Ef2!}<$!~s$L!sr-!#3r&JQ!vn%M!ui1Q1?fAf4!vc%NQ!ub,f@O3S2OO3Q2C!tO7S2P!tD%!t<72M!ut$OO1O3Q2K!sf9Q!sU$dQ!#6y'2?!#6y4!to$Bf5O2!~\$3!s>$!xr$6!yD,K!u5%R!tW+f!y<3LO2S2SO1S2T!#QU%L!uy%f3!sK,8!x_'U!u{+DO3S2V!u=$!s]%K!s]&2!s],7!s]'W!s]+CO3S2X!~x'!uo1!so&6Q!t~62TQ2VO3Q2X!xb:3i2<5Heqo1pB112<!#3^/!vJ$Cf6!~o$!#3Y$!#T>,1Q2T!uo-Q1NQ!u_3YO3S2ZO1S2[!s^$!w1'8!w1,MO2S2\O1S2]f!uC,8Q2]!zB&JQ2\!}[%M!#8h&@!vJ,9!}@1fEO3!#Z7%2^O3!|M31Ef7!sh$!x$$_Q2Z!sQ%`!tl+f0Q!s_/o!zC$`O2!sa%2_Q2[O3g00Z1S2a!s8&ZO3O6!v0,4Q2YO1O3S2bQ2a!s;%2Y!sJ%!uw'!s_%bO3Q2`O3e!t=$<i2=2a0!s2$=!#4G$!{+%N!#?^'!wG15!vd,J!zo%cQ1EfJ!wV'!s[%!vJ,6!vJ2BO3S2d!ux%e!ux/!yg/!z`+!sv+!zU1!y\%!vN1e!vN%5Q2c!v,$d!v,%fQ2a!s;%!tD$!v,'2fQ2e!u{->!#\#&801!#;G$>01f0O1pB2!sG$?2o0!s2$?!sh'Q!t5$PO1O3eO4!#5q90fEQ2QO1O7eQ1EfGQ2B!#=^'Q2a!s7$f?!tg%!#=\'2O2S2gg00[WS2h!#:T$O6i2@6FULL__!tV$@!#CK92F!#?f$1!#?f<1!#?fG3!}8%A!#?fD2g!#@73!#?[=O7!w<%;!s+$>!z3-1Df;fDO2!z9,f?f=Q1QfEQ2!u#$!#Io&2<!}Z$<!yq0<!#C-$i!w^$iO1S2j!y3'jO2!wi;!#@@==fC!so$O6fBQ2j!u1-!yB>;!y<'!t;R:!#H12Q26!#M0&1FQ2!|@$k!#Ap2:!#H$2~O1S2lQ!#P@5!#Gv3;!x9'B!sP0;!#Gv4:!#M#>QfBQ1vQ!#XK,23!wd$3!wd09!wd%m!#GlHQ26!#>O$0Q!uk4Q!#YM%!#Gm-!uh5!#OI&!#Gm6;!{,,B!sZ3;!#Gm9:!#Gm=?!z1$m!#Gm:!yK%:!#OG%25g00]AS2nO3g00]aS2o!yA8YQ18g00_;S2p!#Pg&1Og00`S!y[-O2S2q!y`/!s2&f;Q1Yf0O3S2rf?O8S2s!}#%Q18f>!#QL$Q18f<Q2rO!#C`9Q2sf>!u6'>O9!{;W!#V&5!#Rr'O6!#S:7>!sF+!vY'i2A!#gZ%A010201!}#-:!s+$A!tjT7!#f51|!}741Df6f?O2S2t!#a@'FQ1xO1S2!#eh37!}@3tO1S2!{~$!#e42!}@48!zL'?!sP08!}@57!#a7>Qf?Q1_Q!#u&-x!tY$x!}@06!}@%w!#ZzK<!#ZzG!v`3!}|$tf=!}X&!#dq67!}|2!vL5Q!#d=%!}|78!}|,?!sZ38!}|:7!}|><!}|$w!#Z{M;!#Z{:!zu%9!~P&1zQ2nO3Q!~F:ZQ18Q!~A/Q!~/98Q1Z!~/%xf<O8S2y!~/,;!~/,9Q2x!~/=yf;!~/_7!#k97<!~/=Z!vF0!v8+!~&:9!~&?f0!z-2n!s62!#^x$!#s2/!zP41ef:!~%,KO!#~t64!#~t4^!s3%!#~67!zZ75!zZ,<!sZ35!zZ:4!zZ>9Q1m!zUL8!#lHM!$+0:7e!#xo+kO3g00ao!#x~,6Q!#{c$iQ14f3!#FL&;Q!#{Y$O6!$'9%!|e$O2g00cU!#~f$!#Fg'3O1f;O2Q2h!$,'$O6!#FU?1[!x[5>!sq&2O1f:O2S2zO!$,=@Q!sH3!y33D!su';O2f9!xm&I!y963!y92L!xX<!y474!y4,;!sZ34!y4:3!y4>8Q!$3t$!$3j&S!u=&!#M@$!yLJ7!yLN7!yL>!#3XQ3!$;K%1f;f:f2!$;K%!$;a+;f:!w['8f6O6O7ef1f0O6i2B1H!v>$B!s+$0i2C2!$;}%C!s+$8i2D2H!sD%Di2E2HK!s2$Ei2F2b!vz%Fi2G2b1!s2$Gi2H2k!s>%Hi2I2k!s>%I!s+$7i2J1h!s1$Jo").
Qed.

Lemma free_meta_ctrl m k1 k2 b1 b2 :
  KREL0 RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (free_meta m st k1 b1)) (free_meta m cst k2 b2).
Proof. intros HK HB o st cst ->. unfold free_meta. eapply queue_ctrl; eauto. Qed.

Lemma activate_group_ctrl m k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (activate_group m st k1 b1)) (activate_group m cst k2 b2).
Proof. intros HK HB o st cst ->. unfold activate_group, guard. sync. Qed.

Lemma am_take_ctrl k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (am_take st k1 b1)) (am_take cst k2 b2).
Proof. intros HK HB o st cst ->. unfold am_take. sync. Qed.

Lemma am_carve_ctrl p k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (am_carve st p k1 b1)) (am_carve cst p k2 b2).
Proof. ltac2:(KReplay.run1z (kr_t_MallocCtrl ()) [] "#$$?p%1p%2p%3p'2g001KS10g002cS11g00W_S12g004?S13p,2R1O1pB1000!s+%Q11Q12Q!sB%2!sB3!sX'!sF,g00e;p,1Op,4pansp,4pupdQ12!sQ$!sL$p,2RRf3f2O9g0071!sU5!sR32f1O8p,1O!t]$1g008MS14Q11f0g008gS15f1O1O3S16g00:@S17!sR$5f2O!sY&:^S18g00<8S19g00=PS1:g00=n!tO%2R1O2S1;!tF,g00>NS1<!to:f4g00fWS1=!s5%3f;f:f8O5O6S1>Q!s=%2f0f;f9f7O5O7i203cstpB0120g00h3f9f8f7f6f5f4O6!uY,Q16Q18Q19Q1:Q!tb/Q!t]=3g00i[S1?!s5%2f=f;O4O6Q!s8%2f1f<f:O4O7!x4+120i212st!s2$1i221o!s1$2!t6>4!sw&1g00k6S1@g00lQS1Ag00mkS1Bg00LmS1CQ!z%$oMS1Df<g010eS1EO2O2g012Ag013iS1Ff0O2S1GO2i231c!v:$3S1Hg015CS1Ig016`S1J!ss$174S1Kg018N!s6%8bg019@S1Lg019^S1MQ1:g01:7S1NO4S1Og01:PQ1LQ1Mg01;1!vo$Ng01;OO6S1PQ1KO4S1Qg01;mQ10Q1KQ!s4$<I!s4$OQ!sJ&O4S1Rf;g01<iS1Sg01>CS1Tg01?_S1UQ1@g01A6S1VQ!uq$f;O2S1WO1S1Xg00H5S1Y!sx$1g01B\S1ZQ!s\$Q1Ag01D@S1[!s_%Q!vM%0V7S1\g00VUS1]Q!s%Cg00W:S1^O1!s$;S1_!wC&Ehg01GUg01H2f0O1Q1\Q!s`$2!wS%`O2!wN'af3O2S1bO!~E$IQ!wO$!vB%Q1Rf0Q1Y!s4$Kg01I]S1c!va/J1!va1S1df0g01JJS1e!uq%Q!ul/=Q!tq%Q!tP/ff4O2S1gO1S1hO6Q!wA$KeS1i!u1%!w2$=O2S1jg01M@S1kf0!~j%l!sS%N\S1m!sO&<O2S1nQ1mO3S1oi241xi251an10112400021012500Q1hO7Q1gO2!xI%O:S1pQ!x?%qQ1bO2i262tl!s`/11260!va$rO1O1g01P`S1sg01R:S1t!vH+RUS1uQ1KO1Q1SQ1mg00F9S1vQ1!uI$!tk$wQ!vk-Q1df;Q1eQ1rO1S1xO6O5O1Q1FO3Q1xO7Q1rO2O2f:f8O4O6S1yQ13Q1;O1Q!#5`&Q!va%z!s4$!#3a6f1!#30&!wa'B!wa,>Q!}q%Q1G!wa,{!y$6=!uH$T!{B'VQ1jO1S1|Q!{d'Q!{_$!wi$!yhA!uv30Q1ef1O1!xr$Q!xm0?O2S1}Q!xh,~!vv%!sE&>O2S20!vv%21!xY7!t#%7f1!x\$Q1p!u,%2!{w$!xP823!u7%sQ!xF'Q!xA+!x%4=Q1eQ23O1S24!x%/24O7Q23!x%$;f9O4O7i271m!w#$7!x%$A!vh$gO1S25!s4$!x%F!w^F!wV0!vh%!wQR!yi$!}y4?!}y5f6O2S26O1S27O1S28O6Q1~Q!wO828O7Q27!wL%22!t29>!t265O2S29O1S2:O2S2;!wz9<!wzT<O1S2=!wz0=O7Q2<!wz/!wu-QQ1h!s+$!wmvQ1UQ29O1O1S2>!wvQf1!w;=f1!w:'!vU;?!vUT?O1S2@!vU0@O7Q2?!{Q181g!vZ$8!#4T,!}4%nO1S2AQ1gO2S2BO1S2C!#4gJ!vuQ!vhS!uU$!{3$D!{-?D!vr&f0!vq9E!vqTEO1S2F!vq0FO7Q2E!zH5f1f5!#7j5=!#7j52G!uu6<!#7j3!wU$H!zK025O1S2I!v\V!}]$J!#7m/20!#7c'!#7`&jQ1mO3!vz7JO7S2KQ29O2Q2B!v~9L!v~N<!td$LO1S2M!v~0MO7Q2LO2O2S2NQ1@Q!vLF!vD/!v<%2KQ2:O2Q2C!ty9O!tyTOO1S2P!ty0PO7Q2O!ty%Q!tG$2g00Y7S2RQ12f0O2Q14Q12Q2>f0O3!tr'!s9$!#E`,!#6f/@!#6f57O2S2SO1O1!sm%4!x|$!z%4A!z%7T!v[6@!z%4CQ10f@O2S2UO1S2V!vm+f!#:BV!uK4B!uK69O2S2WO1S2X!#?C5BO2S2Y!#?C+2Z!#?C/AO2S2[!#?C%\!zn7XO7S2]Q15Q!t3%^O!#:w'pQ2UO1!tu6A!tu68O2S2_O2S2`O1!yb9a!ybN@!yb$aO1S2b!yb0bO7Q2a!tL%!tu$!x$F!wn42]Q2WO2Q2`!tx9c!txTcO1S2d!tx0dO7Q2cO2O2O1O3i295Heqo!#R8$9f1!{I32_!tC%!w~$0O2O3!#9n,!uW41!yq<1Q!y?$2ZQ!x_>e!uv$S2fO1S2g!t4$!|;:C!|;7h!t`6B!|;32YO1S2if!vp$j!vpNB!vp$jO1S2k!vp0kO7Q2j!xj/!tWE2i!sI62!v\<2!}O9C!{X6:O2S2lO1S2m!}O6CO2!#9+22Y!#9+;mO7Q2l!#5x$n!vITnO1S2o!vI%S2p!vL&oO7Q2n!z>%S2qO3!#D8,!#@\'VQ2[O1S2rQ2fO2S2sO1S2t!y#0!w'B!#MC$S2u!u%N!sZ$!#P4-!s8%7!{^$2Q!t{2Q!u[$!th$v!s4$!thJQ15!v:&w!vqOf0!ti-f0O7Q2w!te18!}P?A!tN,2tO1S2x!tILAQ2v!x4'y!x4&vO7S2zQ2sO!#ac$!ut/f0!vK5A!tG$!vK${!s4$!vK/5!vN=!#@x$!yR41!t051!#Lg,B!#:Z/!#3/4|!v?>2{O1Q!u^/!u[$S2}!zo%~!uc+f0!tQ/2RQ11Q2~!#NE%|!xT$}O1O2g01S1S30Q2|Q!sl$6Q2xg01TVS31!v2$O6Q1IQ2zQ2t!sU$V7S32Q!v}'6!y~$tO1g01W^S33!sZ+@Q2rQ2gO2Q30Q!|:&!sr&eQ2^O2S34Q32Q!#6V%O6!w=-|!y:A!t&%34O2S35!zeNAQ1eQ35O1S36!|Y/36O7Q35!zo%~O3e!vU$9!s+$5!#4N$!#9k-6!tA%!#Z{$!#9i/!#A#$}O1S37!s4$p!s4$Q2SO2S38O2S39O1S3:!zS1!#<|;!#3#K@!#3#D!#>8N2`O2S3;!#=hR3;O1S3<!}E&3=!v|&<O7Q3;!#6S%3>!#4V4!v3%?!#4V0!twC5!t=&@!ttO!#4V43@!v<$!te+!#4V??!tN,3:O1S3A!tIL?Q3?!v7'B!v7&?O7S3CQ39!#4V4Tf0!td/!#4V,!vK%D!#4V0T!t~9@!#4V,!wU51!t05!#4V9@!#4V53E!v?>3DO1Q!u^/!u[$S3F!xr%G!#4V-!tQ-!#4V$3G!#4V$3E!xT$F!tw%0Q3EQ!sg$6Q3AQ31!v$$!#3X$3CQ3:O2Q32Q!vn'6!yo$:O1Q33!sP+@Q37!sz$8O1O2S3H!s}$7Q38!#4/0!uR@1UQ3H!z3N?!tX$HO1S3I!#3|/IO7Q3H!z=%G!#3|'!#@y$201!#H+$501f0O1pB2129i2:2o0!s2$:!t|&2QQ15Q2NO1O3eO4!#YG90!#YG'2Q!#gz%7e!yP$AQ1z!#7J%!#Z<$!vX%1z!vX%1g!vX%U!s8&1!s8+@Q1fQ15f4!vi%JQ30Q!#lJ$O6i2;6FULL__!tz$;!#uQ:y!#[-/H!w;6;!#4I/1X!#^}21@Q1aQ15f3!tU%K!w_%!sn4!#PeA3JO1S3LO6Q1lQ1o!#EE53LO7Q3J!zX%1qQ3K!#gn93M!y2N;!tK$MO1S3N!y20NO7Q3MO2O2f9f7!wu&!vc9!#z8'!u}&!#z=+ei2<2HT!wJ$<f1f0O6i2=1H!z#$=!s+$0!s+$1!s+$2i2>2HB!s2$>i2?2HK!s2$?i2@2b!~V%@i2A2b!sV%Ai2B2k!s>%Bi2C2k!s>%Ci2D1p!s1$Do").
Qed.

Lemma am_finish_ctrl nu k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (am_finish st nu k1 b1)) (am_finish cst nu k2 b2).
Proof. intros HK HB o st cst ->. pose proof (am_carve_ctrl) as HC. unfold am_finish, bad_answer. sync. Qed.

Lemma am_after_brk_ctrl nu k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (am_after_brk st nu k1 b1)) (am_after_brk cst nu k2 b2).
Proof. intros HK HB o st cst ->. pose proof (am_finish_ctrl) as HF. unfold am_after_brk, bad_answer. sync. Qed.

Lemma alloc_meta_ctrl k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (alloc_meta st k1 b1)) (alloc_meta cst k2 b2).
Proof.
  intros HK HB o st cst ->. pose proof (am_after_brk_ctrl) as HA. pose proof (am_take_ctrl k1 k2 b1 b2 HK HB) as HT.
  unfold alloc_meta, bad_answer. sync.
Qed.

Lemma ta_fin_ctrl m mask k1 k2 :
  KREL RR k1 k2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (ta_fin st m mask k1)) (ta_fin cst m mask k2).
Proof. intros HK o st cst ->. unfold ta_fin. sync. Qed.

Lemma try_avail_ctrl sc k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (try_avail sc st k1 b1)) (try_avail sc cst k2 b2).
Proof.
  ltac2:(KReplay.run1z (kr_t_MallocCtrl ()) [] "#8p8p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2g00=PS10g002cS11Q!s1$4?S12p,2R1O1pB1000!s+%S13Q!sJ$Q!sE%2!sE34Q!s^+!sI,g00e;S15p,1Op,4pansp,4pupdQ10!sT$!sO$p,2RRf3f2O9S16g0071!sX5!sU32f1O8S17p,1O!ti$1g008MS18Q11f0g008gS19f1O1O3S1:g00:@S1;!sR$9f2O!sY&:^S1<g00<8S1=!u{%=nS1>!tP%2R1O2S1?!tG,g00>NS1@!tp:f4g01YCS1A!s5%;f3f:f8O5O6Q!s:%2f;f0f9f7O5O7i203cstpB0120g01Z`g001KS1B!w2$3Q14Q!v^J1f0O9!v+,Q1:Q1<Q!uJ$Q!u7/Q!u2=3g01\GS1C!s5%2f8f7f6!u2%!s:$2f1!s:$5O5O7!xo+120i212st!s2$1i221o!s1$2!sI%i232k2!s8$3i242k1!s2$4i254mask!s4$5i261m!s1$6g01]aQ1B!uw'!yp5Q16Q!xj/!ud[_PS1D!s5%:f2!w\&6Q!s:%2f:!uf$6!ud3!u^%!uY/!u_'72b!u_%7i282b!sJ%8!uq%!uk%!uX%!te>5g00H5S1E!uw$!uq'g01a2S1Ff4f<O2g00ACS1G!sF0bLS1Hg01bjS1Ig01cGS1Jg00DYS1Kf5f0O2S1LO1S1Mg01N\S1NO!vi$!x]&5f0Q1Mf<O5Q1EQ1>!vu$BO2S1O!wI/G!sD$OO1S1PQ!t7$dbS1QQ1LO1Q1NO2S1RQ!u4&PQ1Fg01f=S1Sg01gXS1Tf=O1f0f5O3S1Uf=!uC$LmS1VQ1Og01i3S1W!tI%Q1SQ1Tf>O1f1f6O3f0O4!sU$F9S1X!tR&Yi291xi2:2m1n10112900021012:00!tW+g00C?S1Z!tu&VQ1OQ!t6'g01iSS1[f>!s?$B!vH%\!tA,Q1Y!t%5n010!s#$20000!vN+!vI,f!s;%O!#64+!v^'!s<&O2S1]g01k1S1^Q1IQ1QQ1K!~#$2S1_O1S1`g01kOS1ag01llS1bQ1_O1O1O2Q1H!wD%nJS1c!s=$!wD$O1O2S1d!uo']Q1Z!sC$S1e!ug$!t]%!w$+[fAQ1\f2!ua%!tP&2f0O2O1S1fO4!s[5!to$4S1gQ1`O4S1hi2;2mn!v@2;00Q1h!vC1S1i!vF71!s;6!vF$O!uX%ohS1jf2Q1a!uL'0g020FS1k!uQ&lg021_S1mf2g01R:S1nQ1>g019@S1o!w1&pQ1pg01RUQ1pO1S1q!uH$o!st%3Cg023ag00W:S1rO1O4S1sQ1k!v-%!vs$tO1S1uO5O2Q1Ni2<1a!uj2<00!wa%!{l$v!u:'Hg00AcS1wQ1eQ1\!vy%x!uB'OQ!w`&!wW'E!wW0g!vv7!s`+l!{'-24?S1yf0g01GUS1z!tM$0g025gS1{g026DS1|Q1bQ1tO1g00V7S1}Q!uc$2S1~g026aS20g028>S21Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%pg028]O1!s$~!s$~!s$~!s$~!s$~!s$~!s$WS22Q1|!#<?'Q1uQ1mf3Q1nQ1p!s%$qQ!#;G'3f2O2O1!#;A%!#;<4Q1}g00VUS23!#9F$1S24O2S25Q1|g029<S26g02:TS27Q27g02;1S28g02<OS29Q1tO1O1Q26O2S2:Q25O2O2Q2:O4S2;O2Q1~Q2;!#?3/1Q!#:Z'f2O3f1O4Q1gi2=!#;x0112=00S2<!sc3g!s7-100S2=!#Il%1f0f!#Jq$0Q!#H0-!#BO$f0!#BD%S2>!#G`&g02=nS2?Q29!#CF$!vK$f1O2S2@f2f0fGO5g00QcS2A!#Kj$!s^&0S=S2Bg00TUQ1}Q23!s%%g02?OQ!vj+!w}1CQ10fFpB0000O5i2>1cn0112>!#BD&pB0125i2?3st4!s3$?fCO5i2@3st3i2A2m3n20!vB'12012@12Ai2B1pi2C3st2i2D2m2!sL&B!sL$112C12D!s`0112B!t:$E3st1!sU3E12:!va2Rf<Q1U!va$Q!v&0Q2Bg02@4S2DO1Q10f;!uX'!#Dq0i2F5step!#Ib%F!xS'B!#H_11f;f4!t6$!x|2600O6S2EQ12Q1?O1S2FQ1;g00W_S2GQ1Ff5f=O2S2HQ2G!#Pb8f1Q!#N\-2!#Ia$G!#QT-HQ1IQ1JQ1KQ19f7O!#IJ$2IO1S2JQ!#N7/2!sH+Q2Jf=!#N<%O!st/GQ1P!#J>%2I!#M|&2K!#M|-!#MB%?!tZ%!sw$O3S2Lf?O2!#L]1!sQ&@!#HH$9f8O1!#LW?!t5-Z!tN&!sv2[f@Q1\!srG!#MK@2!#MK6!ux']Q!#LD/!#L<9C!#Gc/fO4Q1h!#K`E!tX71!s;6!#II&!#IR'!#I=<G!tX-S2M!#I@8!#4FC!#W1'!#4C52O1Q!#44'2Q!#3r%HO5!|i02Q!#39$G!|_-!#343!#3,%DO5!~x7!~fK!~_A!t}$Kf=Q2L!~_52Q2BQ!~Z'<!~Z9!~QD<Q19f6!|/&!~V67!u]$2Q!~:$g00Y7S2NQ2G!}S%OQ18!~R$Ff6f>O2f0O3!xL'!s?'8f@!s?'!#\\Q:!#3:/!#RU%!#9U3!#3:$f:!t`%PO1S2Q!#3501f:f0Q2QfA!#3011!#302P!#30'R!#305BO1f0f:O3S2SfB!#3':CO1f1f;!~~NP!~~8!}M$!sm+S2T!#YIr!~|IF!}J0U!#3#MS2V!#WaR!#3&EJ!t^0W!#3&YS2X!#@JB!#@;+!#3,&L!#3,11!#3,%K!#3,EH!#3,tS2Y!u$2RfAQ2S!#>i8!#30'@!t|'S2Z!#33Q@f9!#>^;!#=v31!#=v?:!#=v&[O1S2\!#=v5!sH$Q2\f@!#=vB[!}l+]!}l;!sw&O3S2^!}qBQ19f;!#=vO[!}v<!sr2S2_!#=yn!|n5!#<r;!{U+!#;\MK!#;\9J!{UFG!{Uw`!u$2]f@Q2^!#;_A?!{U,a!{UR?Q19f9!#;b=i2G5Heqo!#oD$Gf!w;%!#;?&9fAO2Q1\O3!#;&=;!#:p>1O2S2bO1S2c!#:p41Q2c!#:pDb!|&+d!|&:1!#:p$e!{}A2f;O3S2f!{{LbO1Q!#:RH!#4u3dfAQ2e!xF&!#4RQO6S2gQ!#Kg&NmS2hQ1Kf;f2O2S2iQ2h!#Kg<!#4]6f0!v_&!#4K0<O1f3!sE&fB!#4O@!si+S2j!wJ6D!sq%!sz$O3S2kfD!wO;EO1f4Q19f=!#4NM!tM%!#4M3E!#4M%!sq-S2l!#KH~!#KH<H!#KH~!#KHOL!#m_C!#KEuM!#6g9L!#6gEI!#6gvm!u$2jfBQ2k!#6gAA!#6g+n!}jR!#K'$6Q!$,A&Q2fO1S2o!s4$!}dOQ1Kf<f3O2S2pO1S2q!}q&S2r!}t52qfBO5S2s!#?D@p!}t+t!}t/f0!}^/g!#5jGpO1Q!|r:S2u!#5m2!wL3tfB!#_1%Q!w$_2GQ1FQ2ffCO2S2v!#ZQ?!tN0rQ!vI<!v9-f0!#3s39!#4m-f=O3O1!#4j>!v$H!s|,DO1f3f<O3O1S2w!v>`2!y_,2iO1S2x!yV+yQ1GQ2NQ1!#RX%zQ18!s9$r!#R9$G!s6&!zH/>f5O2S2{O1S2|!sp&!#RgW@Q!#;g-f!#>D+?f6!t:&?f6O2S2}O1S2~fF!#>UB}!{;'30!#:15GO1f6f?O3S31fGO2S3!#:/9HO1f7f@O3S3!#GUL}O1S34!#:15HQ1\f@!#^K]!#RMeK!#Pm-35!#RMN36!#RMuO!#:/dS37!#RJTQ!#RJ9P!#:2EM!#^Q~1O1Q30fFQ31!#:/4!#RG/E!#^QXO6!#3t/f!#C~/?O1f6Q2~fE!#Cz;!|`/!|F69Q3!#5VA!sd,!|3;Q19f@!#g]x!{'5!#B4;!ym+!#@yMP!#@y9O!ymFL!#e@~!uG$0fE!wg$1O1S38!#@~AD!yuZ7i2H4HeqbpB112Hf1!#905=f4!#K8$!#9t$39g00YQS3:O3f;f5Q2|fEfDfAf?f>Q19f>O1Q2N!wI$!s3$O2O9!#9\S?!#9M'>!t1&!$E]-!t$&!s@%DO5O7e!w^$H!u5&!tr$]AS3;O3!#9\&{!#9\'<Q1GQ!#;{'30!#;{1!$<v&Af8O2S3=!s^&!#;sWC!#;@8f1!#;/5JO1f9fBO3S3>fJO2S3?!#;/8KO1f:fCO3S3@!#;/J1KfBf9!x/%A!~$6KQ1\fC!#;5~!#;5DN!#;5/B!#;5OC!#;5uR!#;5fD!#;5TT!#;59S!#4FEP!#;5~!vr$fIQ3>!#;4AH!#4=J!#f%%!#:W3!|//!{m69Q3@!#:VJ!{T;Q19fC!#:VyC!#:VLD!#:VTS!#:V9R!y6FO!#:V~!u\$fH!wf$>O1S3E!#:UAG!y>L7i2I5Heqb!#ce$I!#:H+!#7U&@f7!#:E'S3FQ3:O3!#6[+IO1f8fAO3S3GfIO2S3HQ2GQ!#y''3?!#x}5!sb&LO1f;fDO3S3IfL!#8XYF!#8X4!#Q[&1!#858NO1f=fFO3S3J!{Q@!#7/sQ!#7//K!#7/OL!#7/uU!#7/fM!#7/TW!#7/9V!|wFS!#^Ju3NfL!y3&MO1f<fEO3S3O!{Y$!#6ZH!z1=9Q3JO1S3P!z%N!#5W<L!#5WLM!#5WTV!#5W9U!w^FRO5S3Q!waKS3R!wdMSfK!vf$OO1!wY;7i2J5Heqo!$aP$Jf1!#3v/3OfMO!#q]CG!~<>!$\6+Q3Jf1O2S3TO1S3UQ1aQ1bQ3TO1!$\,+Q1c!s8$!#IR%O2!~z-Z!s@&!#3#6OQ1\!zG&OO1f>fGO3S3V!}X'!tM%V!$\4$!$\16!tj%4Q3UO4S3W!~/63W!}v1!#3\uS!#3\f!$'@UU!#3\9T!z|FQO5S3Y!z|MZ!z|7O6S3[!#tE$Q2h!wr&2O2S3\!#tA?!#pd;^!#sb-aQ1bf0!y|2!#th,O2S3]!y~/!sB%!#9~:!#e2+QO1f@fIO3S3^O1S3_!z,1_!z,>!sj+PO1f?fHO3S3`O1S3af3!sh$!u#$4S3b!zI7b!zI2!~r9!#iM+!}:'3\O1S3c!}0'\!}04\!v30dQ!#QM-!~$0`f3O2S3e!v~'Q3e!ss4e!ss-!#R01!sq-!u}%RO1fAfJO3S3ff5O2S3gO1S3h!t+'g!t+4g!t+4!#A6QL!#4c;!#Ib+!$h{$!ts'SO1fBfKO3S3if6O2S3jO1S3k!yB9T!#4A+TO1fCfLO3S3l!y:1l!#4A>if6!sP%!t6%mO4S3!$iL63n!#4I~!uC$X!#4Ifo!#4ITZ!#4I9Y!#vM'3p!#4L=VO5S3q!#4LLr!#4L8!#3p;!y@/!xvA9Q3lO1S3s!#FC&t!xq's!#3,@3iO1S3uf6O4S3vQ!xt%w!xt7w!xtA!#A#<o!#A#TY!#A#9X!w^,x!w^>UO5S3y!w^Mz!#568i2K5Heq!$zt%Kf1!#4Y6^f4O2S3{!#4Y+{!#3S3{!#5N/|!#Ni%ZQ!#44$}!#NW0k!#NW4!#3',UO1fDfMO3S3~f8O2S40O1S4!#u1XO!#4R7!z0&f!#:C9W!#4#+WO1fFfOO3S4!#MT&43!v7&42!z7?!se$VO1fEfNO3S44f9O4S45!sc'4f9O2S46O1S47O4!#NH6!#43s[!#43e48!#43T]!#439\!{S+49!{S>YO5S4:!{SL4;!#43M!xyH9Q42O1S4<!xq'=!x4'<!#4&@44O1S4>!xi%?Q!xWI!#3n;!wA+!#3nM\!#3n9[!wA,@!wA>XO5S4A!wAMB!#3n:L5Heqo!%/p$Lf1!~Y0!{k%C!#M;BP!{c>IQ1j!}M,1!#[}$!%#C+!$ik$!x?&VQ1Bf1O2S4DQ42O3S4E!s5%FO1S4GQ1m!#=G%!sO$2O2S4H!~-&XO1fGfPO3S4IO3S4J!$j{7Q4J!s]%KO1S4LO5S4MO2S4N!$k07!%#F'!uB'HQ1w!v5$!t^$OQ4DO!zi-OQ4O!#?@3Q4J!~4'!s@'!uK$4S4P!z/7!sq+G!sq-yf0Q!%#J&Q1{Q!%#@$4KO!$k_,S4QQ20Q!$n$14L!vS&Y!vS&3O2S4R!vS&YO1fHfQO3S4SO3S4T!vS:T!s]%UO1S4V!$nW;S4WQ24O2S4XQ1|Q26Q27!s%$8Q29!t|$O!$n4%4YQ4XO2O2Q4YO4S4ZO2Q4QQ4Z!#592!uS'!vd%2O4Q!vT1!$n0$!#5^/1Q4P!#Jb2!#A]7O6S4!#NX04I!y3%!#NXC!~\2!{P1!#NX'!{H4YQ4RQ19Q4SO1S4]O3S4^!vx%_O1S4`!wq&Z!wq&!vi$a!#Mf+ZO1fIfRO3S4bO1S4cO3S4d!wy:d!se%eO1S4f!wy<!{H=!t`$gQ4R!{H2g!{H0Z!{H$d!{H4^f3O4S4h!{H@`!{HEe!{H1i!{H7f!vU&[!vU&5O2S4j!vU,[O1fJf!{F$kO1S4lO3S4m!vU:mf5O!$v{?!{G%n!{G7e!{G-oQ4n!{G%oO4S4pO2Q4iQ4p!{G=dO3f4O4Q!vS1!{G9h!#G52!#9rR[!#9r9Z!#XeEWO5S4!|`9!$Bm34JO1S4r!s4$!|^[!w^$Sf3O2O1S4s!|i5f0!|S%tO1S4uQ1mf1!$|H81!{z%vO1S4w!{z>S4x!{};!t2$y!{}5y!{}4f1!{|2!tu$4S4z!{{@u!{{Ev!{{1{!{{7wQ1mf2!u}92!{JI|!{J7!vZ$}!{M+~Q4|!{M%~O4S50O2Q4{Q50!{M;!v3$!{L$z!{L@001S51Q4z!{O2!z6E2hQ4K!#7f]!yw4!#7u$mQ19!xH%4aQ4bO3S52O1S5!%'J5f1O1O5S54!#6rQ!t7$!yo%S55!#JH,!#`C+!#6u/53!#Fr%56!#FX0TO1S57!z'$58!z'?!uS'!z/Af1!z-059!z-6!ul%!vE,[Q4jQ4kO3S5:O1S5;!vE6!zA$S5<!zD@5=!zD5!w#$!z@&5>Q5=!z@$5>O4S5?O2Q59Q5?!#6g;!vU$4O4Q!v:1!zA7Q58!z>T10Q4N!v1$!z>h4Vf1!#=PQUO1S5@!#4Q35@Q56Q!y#A4V!#4+C1KQ52f!wa$A!y-1B!y-8Q5AO1S5Cf!xT@D!#3r55A!xU-EQ5D!xU%EO4S5FO2Q5BQ5F!xUd1!xUOi2M1z!xZ$MQ4L!#Y1/4V!#Y14k!vL$:f5O2S5G!$O%YU!#MrH!#@z$\O1fKfTO3S5Hf6!#3Q$I!yg/f!}[%[f]!#Ad%7O2S5J!se&]O1fLfUO3S5KO3S5L!}m2f2O5S5M!#5/BS5N!zT3!#G#$\!tC&!xA$OQ5HO3S5P!s5%QO1S5RQ5O!u+%S!zx-R!#5S/]Q1\Q5L!#EJ2!sn$4S5T!{G>f1!{FHL!v4%U!{F1V!{F5f2!vl&^!uO&8O2S5W!vl&^O1fMfVO3S5XO3S5Y!vl33O5S5Z!#5V@[!|$7U!|$-\Q5[!|$%\O4S5]O2Q5VQ5]!|$;S5^!v\%7O4Q!vL1!|'9T!#EC7!#\RM_!#\R9^!#X7'5_!#EF=[O5S5`!#O$8!#6L<!zA+!y`C19Q5LO1S5a!yh319Q5PO1S5b!yp%c!ypO5^Q!sx$!w+$c!w+Ec!#IIb^!#II9]!w+,d!w+>ZO5S5e!#5M:N5Heqo!%dD$N!#[j/kQ5QO1!#[gBV!#4sH5K!$8f$S5fQ1aQ1mQ5Lf!zr$g!#;6;5UO1S5hQ5J!s`%i!x]-h!x]0^Q1\Q5Y!#3?3Lf7O4S5j!xM5S5k!xE01!#37/!~p/5g!}f&l!}f,5\Q5l!}Q-m!}Q&m!#:S<!}N&!y33j!}9c`!}9:_!y3,n!y3>\O5S5o!}9:!#Y8$11Q19Q1yf2!#6S9Y!#5s$p!#6S0q!#6S,mQ5Yf2O2S5r!vk&s!#5S6p!#5S,tQ5s!w$%tO4S5uO2Q5qQ5u!#5S<v!xp$O1S5w!u&$!#QL^!#85$_O1fNfWO3S5x!$Nt$!zz&1[f_!#8f%9O2S5yQ5xO3S5z!#R&$!#;s'{!#;s55z!$Og%5|Q5y!s0%}!{@-|!{@0`!$'B&!s1$!t@$:O2S5~!tq&`O1fOfXO3S60O3S61O1!#5C6zO1S62f9O4S63!{t66!#R'/!sM$5!zX263!#4vba!#4v9`!zi+66!zi>]O5S67!#Ht@!#3x-Xf8!v|$68Q1aQ5r!w^,69Q!$+R-5{!$Vy4!xw1aO1fPfYO3S6:f;!xw1a!w]&;O2S6;Q6:O3S6<f5O2S6=!tB+!#DOW[!#6Z;f1!yp61[fb!t[&<O2S6>!u4&bO1fQfZO3S6?O3S6@!sE%AO1S6BQ6>!vD%C!zB,6B!zB0c!zB$!s-$!t'$=O2S6D!t'&cO1fRf[O3S6EO3S6F!z=3!t=$4S6G!z57H!#7'/6!#3g56!#KR06I!#3]/6@f6O2!#3Z$6J!#3Z56!#K1,6KQ6JO2O2Q6KO4S6LO2Q6IQ6L!#7\;6@O3S6Mf<!#7_36G!#7_be!#7_9d!{t,N!{t>aO5S6O!#ArQ!yM+!x\D9Q6F!#3Q76@O1S6P!xB%Q!xB7R!sV1MO1!v^7Q!#3Tbd!#3T9c!v^,S!v^>`O5S6T!#AL:O5Heq!&#&%!vT$!~w460f:!~g-61!$eu$!#3i'U!$&m%!}V-6<!#3'$VO1S6WQ6;!}/%X!#4;/6C!$y34!~?-d!}:&>O2S6Y!}:&dO1fSf\O3S6!~D$[!sE%\O1S6]Q6YO!$y[Z^!#4/?!yW'!tk+e!tk&?O2S6^!tk&eO1fTf]O3S6_O3S6`!sE%aO1S6b!z80f!#3n%f!sm&@O2S6c!sm&fO1fUf^O3S6dO3S6e!#3n3`f?!#~$8!#3h,9!#3h6a!#3h0f!#3h0`f9!#3h'g!#3h6a!#3h,hQ6g!#3h$hO4S6iO2Q6fQ6i!#3h<`O3S6j!u1$!|01!#3WSh!#3W9g!{w,k!{w>dO5S6l!#3WU!#3N'!x<79Q6eO1S6m!#3Q6`O1S6n!w}D9Q6jO1!vA<!#3:Mg!#3:9f!vA,o!vA>cO5S6p!#3::P5Heqb!#M`$Pf1!}v66Ff=!~R%qQ6D!s0%r!#3-$6]!#\b/6b!$6m:[fg!|,&AO2S6s!|,&gO1fVf!|o$tO3S6ufA!~T,!tW,f!$Vp$BfBO2S6vO2O1!tN$S6w!~{Tb!~{8!#S<&2!x{0j!~9&j!tM&DO2S6x!u2&jO1fYfbO3S6yO3S6z!yB4[fi!s_&CO2S6{!s_&iO1fXfaO3S6|O3S6}fC!ya9!|YSl!|Y:k!y>,~!y>>hO5S70!|YN!vS?9Q6zO1S7!#<{7}O1!uj@!|&Nk!|&:j!uj+72!uj>gO5S73!#Hl:112Pi2Q5Heqo!&<&$Qf1!{B6hQ6v!xK&hO1fWf`O3S74O3S75fB!#<^$\!{91Q4DQ6{!{0,7!&=+>c!xz+2!w$%4HQ6zO3!y,C?Q4}f1O2S77f4!vK61!vK58!vK=S79fgO5O6S7:!#Sk0[fkQ4R!s-%!{W%EO2S7;!v2&kO1fZfcO3O3S7<O3S7=O1S7!yh%!#RN:!xw&4f0!xwC!%v9+6O2O!%v9$7?f6!{x62!{x47@!{xA!#Nc&S7Af_f!w8F!tZ'5!tZ,Bf5!tZ&!}6?S7C!u`B!so&kO5Q!{;?S7Dfhfgp!&Ev,0!z9$!%Zq%2O1O3S7E!x/+f3O1!wR<!zU>5!u~11HQ1If!#Dx$O1S7F!v55!$E`$7GO!$%0$7Hf9f2fp!zU:o!wl,I!ue1!%4H1Q!t:+!x}-0!#WW$f0O2S7J!t7$o!x}:n!t7,K!t72!xm%0!u|>4!u|7!%-o'7L!u|53!#U9$f3O2S7Mf8f1!th41!th5!#Mm1O6S7O!}=0!t-'Q19f4O1!w1%PO1S7Q!#I\$S7R!}%@!vp/!u=%3!u=+S!w#'f0f:f3!wz42!wz5T!vi8!$%K&7G!%W$K!tK,!u]+f0O!|q&S7U!t_+!tA<7FQ!#Kt-7Sf0O3S7V!t6$!#7;'If5!uf&!sE%W!{xT9!xz0f1!xj58!#B&$f8O2S7Xf=f6ft!xj:s!vi'!{b@f!%=+-Q7XO1S7Y!s~$s!wi:r!s~:7i2R5Heqb!#;1$R!#D;/I!&%G%O1S7Z!#:Q%[fif<f5fsfrfof8!u[,7f<!u[$7O2S7\!tf$\O1S7]!%7A%7]O2S7^!%7@U8!vp+7\!tJ%!%7@/7]!s;$r!%7;+R!xa'ZQ3;O3S7_g00]aS7`!tG7!v?$g00_;S7a!vX'1Og00`S!ta-O2S7b!tf/!s2&f9Q2C!yR%cfrO8S7d!tS$<Q10fq!w=%!|3$Q7cO!#6n:7dfqO7ei2S2a!&0P$S!vGX!yi7!xi+S7eO6!y48q!sI,f!vc+i2T1b!yE$T01!#L5$f0O1pB212R!s+$T!~%:0!#7O;19Q7HO1S7g!#7B'!#6|4eQ7Pg00[WS7h!#94&iO6Q2?Q7Q!#5?%O2S7jg02AVS7kQ!#5C$S7lO6i2U6FULL__!tq$U!w7;O!tr2L!#9C3!#;k%!#7^$!s3&O2S7mf8f1fn!|w:m!vi,n!uO4f2f0O6!sH%!w'$9!#9`$!s+$1!s+$2!&_dIQ7CQ7DO9S7oeQ7oeS7pfefdQ7=Q7>!}%'>O2O;!wk=!#BM%3Q7>Q7Dfg!|P$!#C`+9Q7<O1O3g02CAS7q!s=%7<O3O6!v{A:!t&+!#F:+71!#F:4!#@z2!#F0$j!vy:i!vy,r!#A@>sff!~j,P!s+$Qi2V2a3!s2$V!$8~$!#ID,6ef@!xS%XQ1BO1!#I+1!s<&Q6s!#I1,tf\fB!#DHLD!#DH+ufDf0fi!#8O9h!u[,v!u[?w!vjC!t5%h!vj:!#Y`+7!$g-=S7yfefd!#E+0!#Dst!#Dd8HO2S7z!#Dd&{fHf2fm!vT:l!uE,|!#DdVH!#Dd+}!t7$lO5Q!#JE2!#DFT!#D78G!#D7+~fGf1!#JD7O6S80!#Cq?HO2S81O1S82!#Cq%83!#CqK!#Cb/If3!vx42!vx484!#Cb@z!#CbV7U!tL+!t-<!#CO'!#CB$!#C%yL!#C%'85fLf6fq!z&:p!v0,6!#C+M85O1S87!t%$!#F6:!#B`%7[fffKf5fpfofl!#BC0K!#BC'88!s}$8O1S89!#8@%89O2S8:!#BC_88!tJ%!#BC/89!s;$o!#BC-7_Q!#B0=Q!#B'-Q!#Aq0Q7cfoO8S8;!sq$<!#Ld,!z2$!#Aa>8;fn!tR'V!u_X7IO6Q7K!u?+S8<!#@uu{O1S8=!#3S=eQ81Q7h!#5@%8>!#@p$82!#@p+8?Q7kQ!~=%S8@!#<dA80!#@aKG!#@a08AfGf1!#Vb7!#@CrwQ7yO9S8BeQ8BeS8CfbfaQ75!vQ$!|0$D!{1'D!#@K<!xM>a!#^u'BQ75Q7wfe!&v_/BQ8DQ7yfd!#>a3!#bx$201!$:}$<01f0f2O2!w;$Qi2W2o0!s2$!#4-T]!#hN>Q6]!#dz/eQ1\Q6`!#s;3[f>!#gYhg!#5/9!#mq+8E!#>R<fcO5S8F!#gYT!u^9n!#gR6[O1!uc@!#gRMf!#:v9e!uc,G!uc>bO5S8H!#gR8!yT&!#{T&rQ3;O3fXf>Q!#DEK@!#DE'8If@!$&I%!$&'>S8J!unB!so&dO5Q!$#<>S8Kfaf`!#Ca~!#Ca<DO2S8L!#Ca%8MfDf2fiO5Q!#Fq2!#CCHD!#CC&!sn$hO5Q!#FR2!#C@jC!#C@&fCf1!t8$!#zF2O6S8N!#C=?!ur$OO1S8P!%i]&!#C:VEf3!#Jb32!#Jb38Q!#C:?8L!#C:Y!tL'!t-<!#C:~!#C:+H!#C:+RfHf6fmO5Q!#IxA!#Bt1RO1!s`$!#Ig:!#Bq+bfGf5flfkfh!#Bq0G!#Bq+S!sz$SO1S8T!#:f&T!%nMW!#Bn,S!tG%!#Bn0T!s;$k!#BnlkO8S8U!sq$<S8VQ!#s%+!yi$!#Bq?UfjO7eS8W!se$!#BtX6~O6Q72O7S8X!uH&!#Btt8MO1!#3+=eQ8O!#Bq$DO2!#Bn%P!#Bn'Q7kQ!}k&!#BhAN!#BhKC!#Bh/fCf1fgO5Q!$'b2!#Beq8JQ8KO9S8YeQ8YeS8Zf^f]Q1yf8!$3<6\O!$3<-8[!$3<0[f8!$3<&8\!$3<6\!$3<+8]Q8\O2O2Q8]O4S8^O2Q8[Q8^!$3<<[O3S8_!x'$_O1S8`!|f'`!#DNW]!#Af'>Q8_Q8Jfa!#DN/>Q8`Q8Kf`!#DN,!zF:P!zF?!tQ>Z!$VF<6X!#Ae,W!#Ae/bQ1\Q6@!#DE3<f;!#A`6S8a!$8]/5!xG7V!xG1b!xG,6=!x@&c!x@7V!x@-dQ8c!x@%dO4S8eO2Q8bQ8e!x@=<O3S8f!u,$!$8Vad!#FH9!$AO+8g!#Cc=`O5S8h!$_{R!wjDP!#FQ6<O1S8i!wr;j!sS08fO1!v=<!#FzMc!#>^9b!v=,!$;m>_O5S8l!#Fz>O!#Fz&U!#Fz$Uf;!x#C!#Fz+=!#Fz+mf=f0fb!x<:a!t},!$Z~=S8o!v4B!t5&aO5Q!$T+>S8pf^f]!#G@~!#G@<AO2S8q!#G@&rfAf2!#L131!#L14s!#G^V!$;}&2!t4$e!yC:!$Nc+8t!#G|8S8u!#H#b@!#H#'@f1!#Ls7O6S8v!#H#?!vY$wO1S8x!#d>&y!wn<!#H&?Bf3!w;$!#P$2!$26'8z!#Gg&q!#GgY!t1E{!#Gj~!#Gj,E!#Gj+|fEf6!#q531!#q538}!#H0N|O1!s~$!#JN8S8~!$Du'7[f_fDf5fifhfe!#H30D!#H3'90Q19Q90O1S9!&7^&91!#H3a90!tG%!#H3/91!s;$hO5O7eS92!#>L$!#H6ahO8S9!#t8$<S94Q!#qC+!~2$!#H6>93fg!tX$!#4X$!#d+YvO6Q7xO7S96!#@n]!#H6ArO1!#3\'!#3>4S97eQ8w!#H9$AO2S98!#H<%x!#d++99Q7kQ!~'%S9:!#HBBv!t^2!#HB<@!#HB0@f1!#X|7O7S9;!#HEpoQ8pO9S9<eQ9<eS9=f[fZQ6<Q8i!#FT&iO2S9>!#FWUZ!#Au';!sx$of^!#FW/;Q8iQ8pf]O5O7S9?!#=X%!xj:O!xjC!#AT;!#3z$!$u2-pO1S9@Q5WO2O1S9A!#Au+9@!#Au/_Q1\Q62!$lD6YO1S9Bf8O4S9C!#Ax59D!sV,5wf8!#As39C!$_lb`!#;g9!$t,+9!#de>\O5S9!#de87e!$sz$5vQ9BO3g02DiS9G!s8%5Y!$&NC!y'=!$zQC!$zB,!%:<24DO5S9HO2S9I!$`|+9J!sf&5iQ!$yOK9I!#Jl$9KQ!$yO-9K!$yO+9L!$yO$9!$hq;S9M!$yRK!$x6;!zv<!uN/!$|j?9B!$|j3af7O4S9N!$_xA1Q9M!%&-'!z]3N!z]c_!z]:!%,w+9O!z]>[O5S9P!#Ic>Ni2X2a!#;K$X!$/j,5C!$/^-!%Kv-k!$BL$!yx$N!yY-QQ!%yn/!zG%I!sM2!$tW6!$u6$!sK4!{{RX!$srD!$zEB6!$WI35zf9O4S9R!xs69R!xK2!s74!#RXSbO5Q!#L|>f^O5S9S!$pCZ5}Q64!${N4!s757!$XU=!$md2!#3r%!xx/T!$aI$9A!y$05}!xk16X!$yJt6H!$u/4!$skV6R!$r?4!$p{:!$d^>1!$pr%5~!#;l$!$pc%6W!$d[0B!$d[36]!$d$56^!ss$3:O3S9V!vXT_!$cvMg!{v$u!#]-3ef@!#zMh!#rw6!{Q0eO5S9W!$bbcg!$bb&uO1S9X!uG4m!uG@!#7PM!#hJ6!uG0dO5S9Y!yZ?!$b646b!$ae8c!xw-Z!xa>`!w_+2!v'%4H!xD$!wjB!$BQ%!#ua6!uI/S9[fdO5O6S9\!$a=2hQ4RQ75O3S9]O1S9^!sA$!#SY:!w3&!$`qD!$`\%!#Q+6!yT3!#S{'9_f\!$`>C!$_8%!zUCS9`!tpC!so%!x}CS9a!$A{~!$A{5!$_I%!#vKE!#O]-!$^n%!$A0s!$^+%!$@s99b!yf,!$]AM!$]23!$?$?!$\l^!$\Y%!$@0~!$@0>!$[v%qO5Q!$?UL!$[S%!$?MF<!$?M,7\Q7]Q!$ZBhp!$ZB6!$>}/!$<ds!$VS%!$<\:7PQ7iO6Q7jQ7l!#NPA9b!t42!#W4+!$UV%!$;s~!$;s%9`Q9aO9S9ceQ9ceS9dfbfaQ9]Q9^!#^v&^!$U8I9^Q9a!$;;%!#7['8DO3Q7q!#7h+!v4C\!sx+!#9[+9X!$U-J!#{_6!#6#0efc!$=,3!s+$!#Kv-6q!$TVBY!#;z,ffYf?!#8`A!#o;,A!#o;'9gfA!$96%!#ke2!u'1h!utB!so&!#_06!so1ifbfap!#nu~!#nu;EO2S9j!#nu%9kfEf2fjO5Q!#gPA!#nW9E!#nW&S9l!sq$!$31=!$7:cD!#n9&S9mfDf1!$9?9S9n!#n<?!ux$oO1S9p!#n<%9q!#:+XFf3!vZ$!$];2!#:+19j!#:+Y!t-D!#n6~!#n6+I!#n6'9rfIf6!$d@3!#n6&!$d@+9s!#:_J19Q9rO1S9t!t%$!#<k:!#:g+cfHf5fmflfi!#n60H!#n6+u!s}$uO1S9v!#6>&vO2S9w!#n9`u!tJ%!#n90v!s;$l!$7FllO8S9x!sq$<Q!%$]+Q10fi!#n3?xfk!tR'X!#n0X|O6Q7@!u?+!#=Mq19Q9kO1S9y!#32=eQ9o!#n,$!}_$z!#n,$9p!#n,,{Q7kQ!}t%S9|!#:iBn!#=w;!#n,2D!#n,/S9}fD!$D'%!$975!#>>ohQ9iO9S9~eQ9~eS:0f_f^Q6`Q6n!z~&6n!$5[W^!#P;'?Q6`Q9hfb!#n&/?Q6nQ9ifa!$S'Q!s+$!#3uT!$5g78aQ!$1RN8jQ!$-j@!$Nf&9!$-j,8oQ!$+[F8uQ!$$J-8yQ!$##-!#~$7!#{\%!#4L$Q!#yq%!~aA!#yB2Q!#xu%XO9Q!#x9&!}2C!#w>%98O6Q99Q!#vt,!#uaJ!#u2&:1!#u2,9>O;Q!#sy&!$;UrW!#oJ<!#srB5!%Av35Yf8O4S:2!#[/5:2!#f4ba!#;%9!%`e+:3!#Ch<f]O5S:4!#o@SAQ9D!#uV4!#t:;!t;$!$7@&9T!{T%Rf8!uYC!#G'+:!#G'':5f:!#nZ%!%u5>S:6!t+3!#G'1!so&^O5Q!%qx>S:7f[fZ!#G'~!#G'<>O2S:8!#G'%:9f>f2!$<131!$<13::!#GIV>!#GI&!t4$b!#rZ9!$;@+:;!#Gdx=!#Gd&f=f1!#nT7O6S:<!#Ga?!vV$=O1S:>!$Wx^?f3!w5$!$?z2!#G^1:8!#G^Y!t-D!#G^~!#G^+B!#G^':?fBf6fgO5Q!$eG2!#G@?:?O1!s`$!$97:!$6M+\fAf5fffefb!#G=0A!#G=':@!sz$@O1S:A!#?=%:A!$6Ma:@!tG%!#G:/:A!s;$e!#?;,!#G:aeO8S:B!sq$<!$@:,!}W$!#G:>:Bfd!#G:`8sO6Q8t!$P1_!#G:@:9O1!~{+!~]5eQ:=!#G7$>!$WQ&:>Q!$WQ-!}D&!#G-@:<Q!#G-J=!#G-/f=f1!$Gq7!#G'q:6Q:7O9S:CeQ:CeS:DfXfWQ5YQ9B!#O'&B!#G'WW!#>>'8Q5YQ:6f[!#G'/8Q9BQ:7fZ!zn,!$6+W!tQ>T!#A1=Q!s/&!$6F+GO1S:EQ4jO2O1S:F!#AR+:E!#AR/\Q1\Q5!$Q=35:f5O4S:!%tM5Q:!#|:2:!%rTc^!#<%9!&1B+:H!#Ac=ZO5S:I!#AcS!vU'!v=Db!v=4;!v=%J!v=7J!v=3J!$1fb]!#>29!&n3+:K!v=>YO5S:L!$1f?!#Nj6!zo&N!#Nh>!$=u>!$2>'4\O1Q1aQ4W!$+='!zo34KO1S:MQ4H!#3@$!wU+M!wU0Y!wU$7!wU34rf2O4S:!$6T7!sq'4L!$6`/!&V$7!&@P0:O!&V$6VQ1mQ5!&V%35C!&UvA:P!$^]54!&@$,:QQ:PO2O2Q:QO4S:RO2Q:OQ:!$2_-!&5U17O3f3O4Q!up1!&;w7:!$9+cZ!zD:!'&^'!zA>VO5S:S!$@`;mQ4rQ4MO2g02F[S:TQ4J!s6$O6Q1K!xN%2Q7h!&nM%O6Q1[fXQ4HQ19Q4IO1S:UO3S:VQ7q!s>%4IO3!sc%:U!sc+I!sc%!#;+?4[!{8F!&v-$!&qR?4DQ4<O3S:W!#M4$XO1S:YQ1mQ:V!&dz8:!':F$:ZO1S:[!&hQT!t1%\!&ps3:\!|R0XQ1\Q:V!|R3!tv$4S:]!|R?:Y!|RD:Z!|R1^!|R6:[!xa$^!$Du3`!|RC_!|R6:Z!|R-`Q:_!|R%`O4S:aO2Q:^Q:a!|R<!v$$2O4Q!up1!|R9]!|R2!'-68!#6T&Li2Y2a!#@S$Y!%J$33l!#Gz$bO1S:c!#tV-!#>B;N!$HqB1QQ40O1S:d!zU3!s=%!|y%4!z>646O1S:fO5S:gO2S:h!z:N41!$No%!#6k,!&_f0VQ1\Q44!z233~!#Yx$i!z2@e!#7^D6!z21j!z27f!ur$!&fa8Q42f:O2S:kO1S:l!&wX<:m!zG&!&o776!zG-oQ:!&o7$:oO4S:pO2Q:jQ:!&o7=4O3f9O4Q!v,1!&_N7:i!#BPbX!#BP9W!#7sETO5S:!&xq::r!&xq+46Q!&xg^Q!wU%!&h/::UQ!&gZX!$An%:!+/q'!&gZ7!#5~$U!zr%S:!&m~,4<f:O4S:v!zu?!&gRC!&g>A4]Q!&fiA:w!$S$,>Q:w!&fU+:x!&fU$:x!#5N<UO3f;O4Q!u=1!z,9v!#5NI!y7$!&fU&:h!uH$!xlY!xd2:lf!&fUQ!yR%y!x[+z!#3X,yQ:uQ!x,7S:{!sM-l!#4#C!'%:$;O2S:|!#410}!&f[8:|O1S:~!&f[?;0!#;'6|!#3b+;1Q;0!x[$;1O4S;2O2Q:}Q;2!x[~!x[;MQ:f!$K=/:lf!&fV84Sf<O2S;3!&;|YS!#;CE1KQ4bf=O2S;4O1S;5!&fI44kQ!&egE;6!yf3!sw%7!&3h&;8!y?,;7!#3?/[Q1\Q4k!#Kk3bf=O4S;9!z56;!+do'!&eII4kf>O2S;;!z40;<!&eI:5HQ!&dgA;!&s?5Q;;!z4->Q;!&s@$;>O4S;?O2Q;<Q;!&s@;S;@!u}%>O4Q!um1!z78;9!z72!'@w8!#U%>!w}+!weDl!we4c!we%A!we7B!we=;@!ss%!u[$A!u[EA!u[3A!$N{=!&aq2;4O!&aqCT!|6F;;O1S;C!$fN%4kf!wu$D!#6K;!sV%E!$;5%S;!#Y#,;!#Y#6H!v|4kf!yK$!&Qe6;!&Qe0!$gA0!{9/;D!zi&I!zi,;>Q;I!zT-J!zT&J!#BF<!zQ&!w_3!#]l3!#\?:!&`NIHf?O2S;!'>r0;L!&`N0Hf2O2S;M!uO&N!}:7!'=^,;OQ;N!ud%OO4S;PO2Q;LQ;P!}:=Q!wT$O1S;!$L`@!#RRF5Kf@O2S;SO!&N_&5K!&`&0;T!yQ4SO1S;U!$V\%S;V!yQ-U!yQ0^!$YK%5X!&_T8KO1S;Wf@O4S;X!y^7!#QS+f0!sM%!+]%1Q;X!xS2!$i=:!#@W&!|?+!tK$[Q1aQ;M!ue-\Q!$bk-;Tf!&^1;5xfBO2S;]!vZ,xf5O2S;^!sv+!#;^WY!~N<f1!wS3!&Sh$CO2S;_O1S;`!&=z%S;a!w]-!'>f-[faQ1\Q6:!$]z30fCO4S;!'g{5S;c!~00!&\o6;_!{~1d!%Co00!&\o+;e!{{7_!{{-fQ;e!{{%fO4S;gO2Q;dQ;g!~a<60O3S;hfC!~d5!'j,2!#MoScO5Q!#}~2!#MT/_O5S;i!#:xQ!x9+!woC19Q6:O1S;j!|Q660O1S;k!x#%l!x#7m!sV0;h!&G/%!vC2l!vC8!#b%M!#tV6!vC0^O5S;n!#;`=!&\,85XfAO2S;o!|s,Xf!&\0/;p!&\01;]O1S;qQ!&Nu$S;r!~01af!&[~;6?fEO2S;sO1S;tQ7;O2!#FYY\!}y@!x]'!tD&EfFO2S;uO1S;v!xo0d!}`$Z!}`4EfF!&ZaW;u!}Z1w!}Z1E!&Za+;x!}Z7u!}Z-yQ;x!}Z%yO4S;zO2Q;wQ;z!}Z=EO3S;{!u1$!sJ2!}IS!$S^BfbO5S;|!}IV!}@+!wO619Q6ZO1S;}!}@7EO1S;~!w_D9Q;{O1!u{<!}%N!$UjBfaO5S<0!}%>!$t<9:!$F4$S<1Q6x!s0%2!|r%;t!#P$/;vf!&Yt86_!&%K'3!s?%f!&/F,S<!$t`0!+TW$BfJO2S<!$2b$3:O3S<5!}-Ta!}-8!#I`&3!xB0i!|k$|!x:374fK!$tjhkO5Q!&R=>fgO5S<6!zdN!u?>19Q6|O1S<7!z[674O1!uL@!z5N!$V<6!uL0fO5S<8!z5?!s+$L!$tu4!yS&d!$Uu$!$u%'2GQ4D!yU/9!zt04H!yV&KO2S<:!yV-;!y@>b!x>+3!vb%4R!x{$!xIB!$qm%!$]u6!u{/S<<!$4n$S<=!$uI2jQ4aQ6yO3S<>O1S<!$b?$!#I<:!we&5f!&W<M7O!$Ba&<@f7!&ToE!&<l$!s2$6S<Af^f4!u~C!$v_$!{ICS<B!u,B!so&!ylCS<Cfgffp!$Cb~!$Cb;:O2S<D!$Cb%<Ef:!&Dl&!%Pu3!u]1!$CD8!$GG$0O2S<F!sq$nO5Q!&C64!un$!$C%c!&W8$3O2S<Gf9!&Di%!$_14S<H!$C+?!ux$IO1S<J!$cg%<K!zu@!u}0!$C/-;f3!&HH9!z=%!#n#%<D!$C/Y!t-D!$C/~!$C/+!$Hq$8O2S<Lf>!&Rz%7e!yF@f!$C//<LO1S<M!sc$rO5Q7f!uG5!$cI+hf=f5frfqfn!$C20!$Hr$7O2S<N!s}$NO1S<O!$;D%<OO2S<P!$C5_<N!tJ%!$C5/<O!s;$q!$cIlqO8S<!$r/$<Q!&;P+Q10fn!$C5><Qfp!tR'V!&R6k!&Qk'!&R39!&=>'!$d#}<EO1S<R!#3J=eQ<I!$Cn$!}w$S!$Cq$<J!$d#+<TQ7kQ!~4%S<U!$/qA<H!t^2!$Cw<!'=]%!$d#&<Vf9f1!$kR9!$Czo<BQ<CO9S<WeQ<WeS<XfdfcQ<>Q<?!{\'?!${?G4Q<?Q<C!&O7%!#=Q'19Q6yO1!${D$!#=c'!vXC!,eF&2!#?V,<7!${DD!%36+!%47>S<Y!$M1/!s+$L!s+$!${J4!#BE%Z!&<x&!${V-2G!${P'!#BO,ZQ!${q6!#BT$IO2S<[!#BT,\f[fJ!#>}A!#@;,L!#@;+]fL!%8]F<^!vSB!so&!$~qC<_fdfc!#?:~!#?:<PO2S<`!#?:&afP!%,S%!%4T4!#?:FP!#?:&!sn$!%,58!|a%!#?7bO!#?7&fO!%-G&8!#?44b!#?4?!ur$cO1S<d!$[:^Qf3!%9#>!#?1'`!#?1Y!t-D!#?1~!#?1+T!#?1+efT!%6X&I!#?1N!'8j$6!#AO;!#?-+efSf5fofnfk!#?-0S!#?-+f!sz$fO1S<g!#6P&g!$[:a<f!tG%!#?'0g!s;$n!#?'lnO8S<h!sq$<Q!%#E+Q10fk!#?'?hfm!${NaNO6Q7!&PK'RS<i!#>Pu!'MW$!~`;eQ<c!#>M$P!$[=&<d!$[=/!}G&!#:jAb!#>DKO!#>D/fOf1!%,T9!#>Ap^Q<_O9S<jeQ<jeS<kfaf`Q6tQ19Q6tO1S<l!zw'l!$[EW!%L_+JQ6tQ<^!%Kg$!#=z'JQ<lQ<_!%9H4!#=&%!#Z#$!$Sd0f?f2O3!w@$!${RZ[!#^=>Q;t!#[}/cQ1\Q6E!#h'3?fE!#[p7!%X/O!tB?;~!#dn6?O1S<m!tJ;T!$G}>!$}4&<2!$t^$VfE!#?fLG!#?f+nfG!#rNES<!&+ZB!so&!#ozBS<pf_f^!#?f~!#?f<KO2S<!&+Z&<rfKf2!$mcF!#?f9K!#?f'K!&,J%!&$&9!#?fcJ!#?f'Jf1!#lw7O6S<s!#?f?!ur$!~e$u!#?f^Lf3!&Af9!ua$!#?f'!&'mZ!t-D!#?f~!#?f+O!#?f+vfOf6!#C{9!#?f>vO1!s`$!%>x:!#?f+`fNf5fjfiff!#?f0N!#?f+w!sz$wO1S<x!#7m&x!#?fbw!tG%!#?f0x!s;$i!#?fliO8S<y!sq$<Q!&S3+Q10ff!#?f?yfh!$sza}O6Q8Q!#W5~rO1!~]>eQ<t!#?c$K!#?c'u!#?c0u!#?cFs!#?cKJ!#?c0J!&8'%!&,$4!#?cpoQ<pO9S<zeQ<zeS<{f\f[!&LM:;sO!#}$-<|!#}$0?!&LM+<}!#}$6s!#}$+<~Q<}O2O2Q<~O4S=0O2Q<|Q=!+>I;Q6?O3S=1Q19Q=1O1S=2!|]&=2!#ALW[!#AL'EQ=1Q<of_!#AL/EQ=2Q<pf^O!&LM{!%wE<Q;r!#?},q!#?}/!%w=$0!#?}25xfB!&GY7=!#w#-!&LM8!$7}$!xG+=4!$@D,^!x@%=5!x@7]!x@,=6Q=!-Ca$=6O4S=7O2Q=4Q=7!x@<5xO3S=8!u,$!sJ1!%wuS!vND;k!$=&6xO1S=9!vV;:!sS0=8O1!ty6!%xf:!$|5%!$1?&p!#Cs$S!'/0C!',d%`O5Q!'}:>S=;Q!#C^@!so&_O5Q!&%E>S=<f\f[!#C^~!#C^1!',w%dO5Q!&Q&2!#CF=!',D%!%4E=0S==!#C7W!',2%!#Gq6O6S=>!%FN,!'+e]!&<#8!#AS$S=?Q!'+Je!t1A@!#Ba~!'+8%!&lW8Q!#BL9!''j%!#De8S=A!%7F-]fKf5fgfffcf8Q88Q89Q!''Ehg!#A}/!''E%!#je$S=!%61$!%6|bfO8S=C!sq$<S=DQ!&QI+Q10fc!#B'>=Cfe!tX$E!se$!#B-YEO6Q8GO7S=FeS=G!#:l\!#B4=!''I%!}X9S=HeQ81Q8>O6Q8?Q!''&C=>Q!#Aq:!'&c%!%8<8S=I!#AXo=;Q=<O9S=JeQ=JeS=KfYfXQ5xQ=!'2i&=9O2S=L!#?jU!,9X+B!sx$;f\!#?j/BQ=9Q=<f[O5O7S=M!#9K%!x#:!&E`[!$On$!$RU/KO1S=N!&0+%S=O!#<L+=N!#<L/]Q1\Q;W!#<L6HO1S=Pf?O4S=!'~S6=!'~S,;R!'r%1001Q=!&352!+?X:!&DD%;QQ=PO3Q9G!s3%5H!&D?]!$\wC!$\o,Q9HO2S=S!$Hw+=!$VH&;FQ!$[hK=S!#BJ%UQ!$[h-=U!$[h+=V!$[h$=V!#B5:S=W!$[kd!yA<!uN/!$_'?=!%<C34lf!u8$X!$IBA1Q=W!$bs'!y$3!$XP2!%8#A!s+$!%$K-:~!&Ba6;3O1S=Y!&<c2=ZQ!&B]4!$k\%!&B]@!$Yb$!&B]bV!$XjD!$]#B5!&7D35Kf@O4S=[!}H7\Q=[!w900!s711!&JPV!t{/;Y!$]\0!$]mQ!$SA5!}=&!w}/]!$I7$=O!x,0;Vf0O3S=^!ws,;r!s9%_!waT!$]M?;c!$Z$0!u[$!$Y&U;m!$WS0!sn$n!$LRP;oO1S=`!'SY%S=a!$%/$=bQ;q!$LN0`!v&%c!$LQ/;t!s<%dQ!$L69GO2S=eO2!$&0&=f!vjT^!$L6MfQ1\Q6!+y836_fH!#kR8l!$K8c!+-2'dO1S=g!#l}6_O1S=h!tQ;p!$J=V;vQ1\O3S=iQ!$Iy:HO2S=j!wA-k!w'>_!$Iy0fQ4R!vf$S=l!u?$!$I|C!#k66!#PW0mfcO5O6S=n!$I|2gQ4aQ6tO3S=!zM$p!sA$!#LS:!$I|K!$Ig%!&DTF!#Lu+qf[!$IgJ!$1SC=r!tpB!so&!$1SC=s!$1S~!$1S5!$IO%!$1;Q!$I:%!$1%s!$H}%!$0o9=t!yf,!$HX^!$0MF!$HX^!$0M~!$0M>!$HC%!$08P!$H;%!$03F=!$03,<NQ<OQ!$Gkho!$Gk6!$/f/!$,Ms!$Do%!$,H;IQ<SO6Q<TQ!$DMC=t!t42!#QW+!$D-%!$+k~!$+k%=rQ=sO9S=ueQ=ueS=vfaf`Q=oQ=p!#QT&p!$D-I=pQ=s!$+3%!#7['<l!$D%$!#7h'!v4Cn!$D%0fQ4RQ=gO3S=!'jfC!#9^$!#qG6!#6&0xfb!$D+>!#Ie-<!$C`-=yQ!$Cc?FO2S=z!#<>,{fXfG!#8yA!$&{,I!$&{'=|fI!'PqF=}!v2B!so&!'PqC=~!'Pq~!'Pq@MO2S>0!$&{%>1fM!'Pq_M!$&{'M!'Pq~f3!$HZ%3O2fL!'Pq<>2!$&{?!ur$3O1S>4!$&{^N!'OKB!#:<$>0!#:<YN!'PS~!'PSLQ!$&{'>5fQ!'PSV>5O1!s`$!'PSFP!'PS8P!$&{'>6!sz$6O1S>7!#6,%>7!$&{a>6!tG%!#:{/>7!s;$!'PSK!'O|2Q!'OW%YO9Q!'Ns}>1O1!}->eQ>3!$%L$M!$%L&>4!$%L/!{m&!#8r@>2!#<$;!$%L2L!$%L0L!'Ns~!'Ns+=}Q=~O9S>8eQ>8eS>9f^f]Q6ZQ;}!y=&;}!'M&aGQ6ZQ=}!'M&1GQ;}Q=~!'M&/!s+$!$B%><!$B%c!$#o7=3!#|vO=:!#{R;S>:!$@J0=a!+8=$>;fSfB!#k&$!#y|D==Q!#w31!#v5-!#u67!#sJ%RS><!&>^$!#r/%RS>=!}7@!#q[2Q!#q6%YO9Q=F!}7I!#oY<!#nbJ!#n3&>>!#n3,=LO;Q!#lz&!$,ir!,8M=!#lsB5K!#bI3Hf?O4S>?!#bI5>@Q>!%MR00Q!,1,T=OQ=R!#m>00!#m>>!vR$!$&s&=]!$&s$P!&]MC!&\G%]O5Q!,hn>S>A!so3!#CV1!so&\O5Q!,eD>S>BfYfX!#CV~!#CV1!&\x%aO5Q!&B72!#C>=!&\c%`O5Q!'782!$&s'>C!#C/W!&\Q%!$/-6O6S>D!~f,!&\+^!&0e8!u0$6S>EQ!&\/e!t1AF!#BY~!&[u%!'OK8Q!#BD9!&[O%!'C-9>G!#c=$S>H!#BE$ZfHf5fdfcf`f8Q9uQ9vQ!&[,hdO!&[,5!#QU$S>I!#5T$S>J!$&yacO8S>K!st$<S>LQ!&EH+Q10f`!$&y>>Kfb!t[$M!se$Y!$&yXgO6Q8kO7S>NeS>O!#7|\!#Ca=!&[7%!}^9S>PeQ9oQ9zO6Q9{Q!&ZpC>DQ!#CF:!&ZQ%!$9'6O7S>Q!#C,o>AQ>BO9S>ReQ>ReS>SfVfUQ5HQ=P!#XK&PO2S>T!#C0UU!#C0'?Q5HQ>AfY!#C0/?Q=PQ>BfXO5O7S>U!$&y]!tT>R!#<}=Z!s/&!#rI+3O1S>V!,0K&>W!#=F+>!,Sp-!,jf&!&7>34Sf<O4S>!#}86>!#w\1S>Y!s:1!%P=W\!%w-9!,z3'!#;j<fXO5S>Z!#>pS!vU'!v=Dc!v=4]!v=%!#|$6>\Q>!#|$1S>]!s:11!,UA=!$$>%!#IV6!&9?h47Q1aQ:m!#{m'!yT04C!,>5&>^!v5,4CQ4=Q4!#CE7_!sM,:f!$'F/!&/=7kO!$,y->`!&$16lQ1mQ4I!&$12:~!&/=A>a!$Jy5:k!$Jy+>bQ>aO2O2Q>bO4S>cO2Q>`Q>c!$,41!%dT,<O3f:O4!us2!%iJ74?!{l8!%DTMX!&8i9!&#tJ>d!$5,;mQ4>Q:gO2Q:TQ44!s1$O!&8d$>f9O2S>eQ7h!-3K%!#8FA:r!y{C!&0G41KQ19Q3~O1S>f!#[A$gO1S>h!ti&!&,e4>eO1S>i!&7gT!t#%j!&0[3>!'rQ-!&0[&>!~;3!tl$4S>k!$3d6!sq+h!{PD>!,y:0>l!{P6>i!ut$<!&0[9<!%A+$!{\Cm!{\6>!,xc,>nQ>m!{\%nO4S>oO2Q>lQ>o!{\=>!&0R%!u|1!{\8>k!{\cW!{\:!-_$IS>p!#6I>L!#6I=L!#XuYK!{f$!->B9Q3}!y3$!-8H3SQ1\Q3i!z/%S>q!%`;%3i!-K7>ff5O4S>rQ3h!%Q@8!#>U3f!-=iaW!-=ie>s!#>ATY!#>A9X!xuFUO5S>t!xu7!s:&B!s:$!-9K&>u!sQ0!-=fG!xEB!'NL%S>v!xE'u!-JcAfO1S>w!xM%x!xMJ2!xM72O1Q>sQ!#8K8!uv9y!uv8!|@&K!#Xe%3|Q!/%R$!{nB!z$9IQ1jQ!-V+%!#8V,3gO1S>zQ1mQ3i!#5N53jO1S>{O5S>|O2S>}!#8JM3}!&ZH%!{B,3}Q>qQ>r!#7s?z!#7sC3j!#7s0~!#7s6{!uK$l!uK6:bO1S?0!&AF<?1!#7r$?2!#7r53j!#7r+?3Q?2O2O2Q?3O4S?4O2Q>~Q?4!#7r;3iO3f6O4!u{2!#7r8r!#7r1!-a}8O6S?5!&@,+3!#Xd@!#>h@1Q!v<&6!&@,9>f!&@,Z!,eo$?7!#5@,!&@,4UQ1\Q>f!}t&?8!#6y,sf7O4S?9!yR?!&@,c>!&@,B?:Q!&@,-?:!&@,+?;!&@,$?!0-t;!uP%8O4Q?!&3?D?!&3?2!-oi8!#z&-10Q>}!uH$!xlY!xd2?0f!&@,N:c!xS&!wV,:cQ?8Q!wzA?0!~ND40!~N0?!&8_5Q:e!&?e??!&8W640!~%->Q?!&8W$?!x;$?O2Q?<Q??!x;~!x;;MQ>{!$I;/?0!%nc3:f!$Q2W!-MzC!&Ey0f!{}%I!&?DF?!/P5$OQ!&El1!~>/!-L:$I!#Tq32f:O4S?A!y?>f!~6?!&Ep6!&>b$4S!&>bB?B!$Z5,1Q?B!&E[+?C!&E[$?C!xt;S?D!uF%;O4Q?!&;pD?!&;p2!-Jt:!}b=!w-/!&IP,!v>4?D!&GHz!-U92:l!&=UBQ!z5C1Q!&Jd$?E!$_d&If!v}$F!#Pg;!sV%G!,^Z&?H!#3Z,!-RU-!&k#%4S!z44If;O4S?I!z45S?J!vl01!z+<?F!y\&K!y\1K!y\-L!y\&!,gc<!yY'!yD3I!wZ2!#I=S[!#I=9!-HqJ?M!z]:!&>nE;3!#7]0N!%,-/4Sf2O2S?O!v^&!&m_6;3!#7G,QQ?!&m_$?QO4S?RO2Q?NQ?!&m_;S?S!xc$O1S?T!tx$!#;\X!$aP%mQ4b!&>U0?U!sN&;8Q;!,j7+f0f=O4S?!$fI00!&GKN0!&==+!$cE$?O!tE-WQ!$^>-?U!$c0=mQ5Hf5O2S?X!sg+!$c:}=!&k[-!&;i9S!y'1Y!&Di0K!&;i+?Z!y$7S!y$-[Q?Z!y$%[O4S?\O2Q?YQ?\!|u<5KO3S?]f@!$hP4!$d=r!#Pk-?]O1!tB6!$dOgmQ4k!&8[0?^!$dV1!$dI$!$d<u!xZ/!&6i0!&A04!&6T'?!&oT,;fQ?_!&@s+?`!&@s$?`!x0<60O3S?a!&=V6!$e`X!wn0a!&>X8!$erB!$eL-!$e?'=d!$e//1Q!$KJ-?b!wST!+{I?!'}`1!+xh$_!$d}3ZfG!#W~7!+z+V!tA7=h!tA3;}!tA;H!vs?!s+$!&U~%=i!$dV0DQ!$hg-?c!vR>!'TU+2!tr%4H!v5$!tk$!$a^=!'k5$!'i0C?d!'UM$S?e!#;V/=lO1S?f!s4$!#9j:!$TN&f0!$TM'!#8F$S?gfZf3Q=mQ=xfcfbp!%7&~!%7&1!'{>$!%M3E!$$U-!'{>%!'e%=!'{>_!'je8S?h!w:,!'{>^!$c|=!'{>g!t-@7!'{>~f=!$a@&!$3+K!'{>%!&1D:!$NE+df<f5fnfmfj!'{>qn!$2~/!'{>%m!%QulmO8S?i!sq$<Q!,B>+Q10fj!$2u>?ifl!tR'!&&bX9sO6Q84!%Quz!'}T%!$b}9!'}TO?h!t42!$2i+!'}T%!'h39!$NmomQ=xO9S?jeQ?jeS?kf`f_Q=lQ?f!$2f%?f!'}TI?fQ!$b>'Q=wQ7q!$v%+!v&Ce!sn+!#9;+=hO!'}JI!'zTC?l!'gL4!%-_$!&$~$=y!$cb7!&TG$!#;J%mfWfF!#:sA!$cX,!&K^$1O2S?nfH!$bg%!+rG>S?!%gUB!so&!%=|6!so1pf`f_p!$cX~!$cX;LO2S?!%gU&?rfL!$X`%!%EpA!$cX9!$bF$0O2!sn$!%cj=!$cXc!%hg$3O2fK!$Xw%!%iW4S?!%gU@!ur$tO1S?!%gU_Mf3!$f;>!#;w&?!%gUZ!t-D!$cX~!$cX+!$b&$8O2S?vfP!$bv%!$|?Af!$cX/?vO1!s`$!#>=:!#<9+afOf5fkfjfg!$cX0!%i'$7O2S?w!sz$wO1S?!%gU&?!%gUb?w!tG%!#<^/?x!s;$j!#<^ljO8S?!%gU,i!#<^+g!#<^?yfi!tR'!&$=Y8O6Q7r!u?+S?z!#<aq19Q?rO1!~`>eQ?!%gX%L!$e2&?!%gX0?!%gXF?!%gXLK!~<%!$e2&K!%sh&G!#=C~Q?oQ?pO9S?{eQ?{eS?|f]f\Q6EQ;~!$e2&~!$e2W!+;9&1fFQ6EQ?of`!$I$/FQ;~Q?pf_!#<33!#Q+$!$310!'|Y'!$BV&!$cJ+!$c<~GQ><f1Q!$b|$!%So%!$bF~!$bF0?}fYfX!%l,4!%fO-!&wa$!%kp'?~!#ZD+=6Q?~!%fA+@0!%fA$@!%k[<5xO3S@1Q19Q@1O1S@!%k[&@!%k[X!%Ro-@1!%Ro6@2!%Ro'!$dp~!$dp:>!'|J-!%jk2!'%U-?X!v~%@3!#^D,OQ@3!#^D$OO4S@4!'%6$@!$+t<5HO3S@5!%Rz5!$eBZ!#^E-@5!-G$3!t%$!$eTG?^!$eT+>AQ!$cxF>CQ!$a/1!$`1-!$_24>Hf1Q!$[hA!$[92Q!$Zl%XO9Q>N!y9I!$Y7<!$X@J!$Wi&@6!$Wi,>TO;Q!$VX_!$O}>!#m4$!$Rg$>!#kU,?T!-Xh1001!$Q~M!#rB$?SQ4]!%Y@&!#pm&!%Y@Z!#xbC!#xZ,!%Y@$@7!#i\+@8!ug'HQ!#wSK@7!}4&9!#wS/@9!#wS+@:!#wS$@:!}4;S@;!#wVK!#v=;!x-<!uN/!#zn@]!#eB2:Uf;O4S@<!$%|6!v>0@;!#~Y'!u82@<!u82!'b~;!z}$!$z^$!%Y@/e!%Y@3!$WJ$!%T9-@=Q!%Y84!$,P%!%Y8:=Zf!'GGp!#qg+8Q;:!'BG0000!'BXe!t00B!#xO0!#x`Q!#r_5!|,&!vu/>!#rX$>!#xp0;8!vh2O!#xQt!%[i6!#vAV!%[O6!#um?!%X&+;!07g%=N!%Wg0U!$5R3;q!&}'&1!+rP,!-O>,@?!v<TZ!#qUM!,Kl$?!#qU3:fD!#p:8h!#qUc!tA$<!-^X3;j!tA;l!#qUJ!%[m&!+pL8x!vs-@!v]>[!#q`0bQ4H!v@$!tv$!#q`C!&F,C@A!&1=$S@B!%W'2cQ4R!'0f$@CO1S@D!sA$!#Wa:!#qm,1!#a5@!%U9$!%C%B!%21$!s2$6S@EfW!+pLJ!#`AC@F!tpC!so%!#`AC@G!#`A~!#`A5!#t4%!#`%Q!#t4%!#_os!#t4%!#_]9@H!#t4h!#_;E!#t4_!#_;~!#_;>!#t4%!#^~P!#t4%!#^yF<!#^y,!#t4nk!#t46!#^T/!#\;s!#qv%!#\6:!#qvN@!&tR<!#qv%!#[Y~!#[Y%@FQ@GO9S@IeQ@IeS@Jf]f\Q@CQ@!-,9&@D!#qvI@DQ@G!#[%%!#7[';~!%W'$!#7h'!v4CB!#r$0bQ4HQ<m!#r$J!&WqC@K!&C\/!s+$!%ya4=`!+pLB!-p9,@LfTfC!#8`A!#r8,E!#r8'@MfE!+S7%!+Rq>S@N!utB!so&!%,;6!so1Of]f\p!#r8~!#r8;IO2S@P!#r8%@QfI!,RW%6!'3cWI!#r8'I!&?7%!&;D9!#r8cH!#r8'H!,Rb%!&@I4S@R!#r8?!ur$SO1S@T!#r8^Jf3!&P$9!#8s%!#9{$@P!#9{Y!t-D!#r8~!#r8+M!#r8'@UfM!,^S%!%]%A!#r80@UO1!s`$!#<A:!#:=+^fLf5fhfgfd!#r80L!#r8'@V!sz$VO1S@W!#5l&W!#r8a@V!tG%!#:b/@W!s;$g!#r8lgO8S@X!sq$<Q!-9u+Q10fd!#r8>@Xf!-];'!%;dX6kO6Q6o!$/pz19Q@QO1!~]>eQ@S!#r5$I!#r5&@T!#r5/!}D&!#:0AR!#=>;!#r52H!#r50H!&Jx%!&AI4!#=ZpNQ@OO9S@YeQ@YeS@ZfZfYQ60Q;k!#r5&k!#lAWY!#OW'CQ60Q@Nf]!#lA/CQ;kQ@Of\!#r5X!t]S!#lM7>@!#jnO=R!#jBAP!#WP,!#jB~!#6=$!%Hb%!#4:$Q!%GA%!~R$!%D}%!|EC!#ivm[!#iv:!#q]r!%AP7>YQ!%>PN>]!%<~A!#oR&@>!x6%Mf<Q!#C%K>!#C%+\f>!+Ix%!0M:>S@]Q!#C%A!so%YO5Q!0IK>S@^fVfU!#C%~!#C%<BO2S@_!#C%&`fBf2f^O5Q!+W%2!#C%HB!#C%'Bf2f]O5Q:K!#C%xA!#C%'Af1!%[17O6S@a!#C%?!ur$bO1S@c!#C%^Cf3!+qv7!#C%2_!#C%Y!t-D!#C%~!#C%+F!#C%+dfFf6!+o{9Q!#C%=dO1!s`$!%Y[:!&[F+WfEf5faf`f]!#C%0E!#C%+e!sz$eO1S@!$Dg&@f!#C%be!tG%!#C%0f!s;$!%lT-!#C%a`O8S@g!sq$<Q!,p9+Q10f]!#C%?gf_!#C%`:3O6Q9E!$&m_!#C%A`O1!~]>eQ@b!#C%$B!#C%'c!#C%0c!#C%FaQ!#C%JA!#C%0Af1!%fP7!#C%r]Q@^O9S@heQ@heS@ifSfRQ4SQ4!/'@&4]!#C%WR!#C%'<Q4SQ@]fV!#C%/<Q4]Q@^fU!zn,!%X7rO!#~b<!#y:$1OQ!%QQ23Q45!#o854!1+`1!s71100Q!%>q8!#t^=!tR0>_!%OY0!t1$!%Oj2!%NQ;!v\$!%Es[!%U>D3mQ1aQ?1!#x{'!sD'!%;q$k!0%$%!vh,3kQ3tQ3!+NL?>{!$#>/!%U87bO!$%q/!+VC6?0Q1mQ3~!%U83e!%LZA@k!$r@5:b!$r@+@lQ@kO2O2Q@lO4S@mO2Q@jQ@!/uR<3s!/{t%3!%%$D3!%%$2!|#'!%LZKU!%LZ9!0w~J@n!$0};mQ3uQ>|!%U8$3i!s1$O6!%Ea%!v:$oQ7h!0o%$!$DlC5!yuDh!%U85>wf5O2S@pO1S@q!ta&!%AE4@oO1S@r!%U0T!t#%s!%Cl3@sQ>vQ>x!zy?@q!zyD@o!zy1t!zy6@r!uM$s!%Ta83s!'sM$!{,Cu!{,6@o!{,-vQ@u!{,%vO4S@wO2Q@tQ@w!{,=u!%Cm&x!{,D>x!{,cT!{,:!1DlIS@x!#5l>K!#9J9K!#>yB!1#c:3!2c10!0|B$!%O26PQ1\Q3!00`'!%O/$a!%O/AVO1S@yf2O4Q3cO4S@!0M@6@!0J12!|n5f!%,/>!%TgET!1r%e!#3f8!s:&B!s:$!%PS&@{!sQ0!%PS+Q1KQ!v-$2Q7h!1+e%!#3vA3[!x'=!0s@/P!#SN$|O1S@}Q1a!}m$|O!0sC1@|O!13u9!s@%!xi7OQ1\Q@y!xi0@y!%Z9>Pf1O4Q@}O4S@~!xa7~!xaZ3XQ!|/9!wN8A0!wN:!|Z$Ji2Z2a!}8%Z!#tC,1FQ3@fKO2!#tJ+fGfEQ3I!{:$IO1SA1Q1N!#E#%A1O2O!+2xTEfK!sx$NO2O6fJQA!w]&!tk'!#A5=J!#A5>!tA>!+Vb$!1G&6Q3!&cw$!0ic,3>f!1Fs~!1Fs3M!1~6XSA2!t[7!%`wU3K!%`aZA3!#J;'!%>JKS!%>J9!1PS~!1PS=SA4fHQ3G!zB$!u{%!1FJI!yQ7Ef!1FCe!xG5!~t<!wG+!#=>MR!#=>9Q!wGFN!wGw5fGQ19Q3GO!1F=<!~z%I!#eI%3!#jY$Q1ZQ3=O1SA6!$C3/3Af!+AD7fDf!+Jg\!1SNO!1b2%!02y%!y#;3N!{p3!1WH+!2G5+!zRO!tY<Q19f!0/E'!t^<S!y/3!t^,J!t^>!#_2$!1Jr0!w6$E!/[S$!1Jvi!uA$4DfFO3SA7f1O2SA8O1SA9!#>3%A8!#>32A8!#>3:!s@%!#>3;!s-$4HfGO3SA:!#>?/A:!#>?=!tf$4QA9O4SA;!#6S5A;!#>?1!1GQ;A!,T]0A:O1SA=!s4$!#fT:!#AeC4tO1SA>!vN&4t!vN34t!vN8!0m%%!vI4Q!0m2/`!v0/4zQA>O4SA!&+O5QA!#Xq2!1FXB;Q2h!wB&2O2SA@!%h+B!#Ii8!1IuR[fQQ4afIO3SAAO1SAB!xx1B!#I|@1[fPQ4RfHO3SACO1SAD!1Im0AE!v;7E!y83!1ImIA@O1SAF!{s'@!{s4@!xK-SAGQ!$Y4/!|w-ACf3O2SAHO!1<:&AH!ss4HO!1ImG[fRQ4jfJO3SAIf5O2SAJO1SAK!t$'J!t$4JO!1Ii~!1Ii2[fSQ5OfKO3SALf6O2SAMO1SAN!y29!1Cm$[fTQ5JfLO3SAO!y&1O!~|?L!1Ia&!t2%PO4SA!'?d5QA!'?C2!1F1_!uBA9QAOO1SAR!u>%SAS!uA'R!{EAALO1SATf6O4SAUQ!uD%V!uD7V!uD3!1Co9pB!1Cf;AAf4O2SAW!zR,W!yP4W!{G0X!$Zh$1Z!yi$SAY!#>c/AN!#>c8Q1[fUQ5WfMO3SAZf8O2SA[O1SA\!zKX!1Cb][fWQ5~fOO3SA!$e~%SA^!v/']!wd?[fVQ5yfNO3SA_f9O4SA`!s_'_f9O2SAaO1SAb!$ZV7!1@&vA]O1SA!&A-%SAd!t\'c!y{B_O1SAe!u9%fQ!u#;B!yg>!1=_2!up%g!1=_iA]!,K3CA]O3SAh!#@@$iO1SAjQ!1=U&4H!s-%6;fPO3SAkO3SAl!#b$8Al!#;D$mO1SAnO5SAoO2SAp!#d_P!tP%q!,KR3A!'bx0XQ1\QA!,'R3!u=$4SA!&%t?A!&;\-!#e-8AmO!#e--As!#e-5An!vE&!18{$[fYQ6>fQO3SAtO3SAu!vE:u!#:]$vO1SA!1/B<SAx!#eP$Ay!#eP5Am!#eP+AzQAyO2O2QAzO4SA{O2QAsQA{!#eP;!vV$2O4QA!&&?@101QA!&&?3!,CF:A|!&&?+1KQAk!x}%}Q!&&I^!#A=$!zz7!1=9&AtO1SA~O3SB!13d$B1O1SB!0s6&Z!+HY%!s1$6DfRO3SB3O1SB4O3SB5!wk9B5f4O2SB6O1SB7!wk61!{+A!tR%8!0~Y3B8!{+0ZQ1\QB5!{+3!u?$4SB!%~R?B2!{+DB!,LL0B:!{+6B7!vG&[Q!1<y%[f[Q6YfSO3SB;O1SB<O3SB=!vG:=!14Q;1!#mU,B>!{'6B!,Ld,B?QB>!{'$B?O4SB@O2QB:QB@!{'<!vU$4O4QB9!{'DB!$u=3!1;\IAlO1SB!&iQ$!{%[!{s$t!%o}$SBBQ!1:Q+!166[Am!|c^BB!|_2!|r%!166/B3O3SBCO1SBD!&4;L!15bFBD!#<R%BE!#<80uO1SBF!{_%G!{_?!&4/b!15N,B;O3SBHO1SBI!&4DBB!0cU,5>QBJ!&4D+BK!&4D$BK!zl=D!zl'G!zl@001QBG!zlU0QAp!u]$!y&hAwf!,MKQAvO1SBL!#5G4LQBEQ!x?AAw!#4xC1KQBC!#79$M!#5&0N!xZ8QBMO1SBO!&4^?B!%|=6BM!#4C,QQB!%|=$BQO4SBRO2QBNQBR!xUd1!xUTMQAn!#J@0w!#J@4!#79$!%zl$BS!#b%Y!14uJ[f\Q6^fTO3SBT!14q%BU!y^/f!14q+5J!s-%6cfUO3SBVO3SBW!&5IFBX!z&3!tK'5OQB!tL$Yf!wt$ZO1SB[!14F&B\!zD-[!#47/]Q1\QB!'k?3!sn$4SB!,i?>f!,M{GBWf7O2SB^!zj1_!&6?:1[f^Q5W!s-%6sf!v<$`O3SBa!&6XBBb!{'7^!{'-cQBb!{'%cO4SBdO2QB_QBd!{';SBe!v;%7O4QB!,iRDB!,iR2!%B>T!xR+!w{C19QBWO1SBf!x'319QBYO1SBg!x3%h!x3OBeQ!sx$!uh$!1U+DB!1U+2!$Xa:!%+r41kQBZO!11<jBV!$13$SBi!}-$mQB!,s;$Bj!#Eq<^O1SBk!&JK&Bl!w8-!/6%-!'i|%B!16k3!{C$4SBm!w$5SBn!vx0!%?L0!{f/Bj!z}&o!z},BcQBo!zh-p!zh&!,ip<!ze'!wf3m!wf3!1/x`Baf8O2SBq!~,1r!%P$/Baf2O2SBs!uO&t!}N7q!}N-uQBt!ud%uO4SBvO2QBrQBv!}N=w!wT$O1SBx!u&$!#Eh^1[f_Q6vfWO3SBy!1/t45yQByO3SB!1/j1B!1/j6B!1/j&B!1/j'B!/4K,B!1/j=5~!s-%6{fXO3SB~O3SC0!,O-7BzO1SC1f9O4SC!-MR5SC3Q!1/M3C!-Mf2!1-1MB`f!1-1$C4Q1aQBs!u},C5Q!#hn-B!1-1>[faQ6xfYO3SC6!1-,46;QC6O3SC7f5O2SC8!t4+!#=UW!1,{V6>!s-%7;fZO3SC9O3SC:f<O2SC;O1SC<!&|H&C=!xE,C<!xE0!1,m+6D!s-%=zf[O3SC>O3SC!%=a3!t/$4SC@!x87A!#3N/!&;'6C!,cH0C!1R3-mQC:!&;'+CC!}A6C!,c#,CDQCC!}A$CDO4SCEO2QCBQCE!#4#;C:O3SCF!1&#5C@!z-3!1+C[!w2D9QC?!|88C:O1SCG!v~%H!v~7I!sV1F!1+C7CH!uB3!/9&>!%HJ2!|R&~!1&v/C0!&<70CJ!#i}%!zQ-C7f;O2SCKO1SCL!&KB&CM!}$0C=!}$2!{:1dQ6Y!s-%=ef\O3SCNO3SCOf>O2SCPO1SCQ!1&h~!1&h36^!s-%=jf]O3SCRO3SCSf?O2SCTO1SC!+#h0!1&Z+6c!s-%<[f^O3SCVO3SC!#F:3!sq$!&jm7!|U-!,Ni6CT!|U1X!|U1S!&?;+CY!|U7T!|U-ZQCY!|U%ZO4SC[O2QCXQC[!|U=SO3SC\!1#15!1%0_!vj89QCWO1SC]!|>7SO1SC^!1%0EC\!1%07!'zG@f!,Lm6C?!1#c%C_!,ry&C`!{s%CQ!#OP/CU!#rj<gQ6s!s-%<4f_O3SCaO3SCb!1#U,!1#1~!1#1/6xQ!1#9,MO2fbO3SCcO3SC!+#]31[fiQ6{Q!1#2,LO2f!u4$eO3SCf!0|79!0}_mCdO1SC!+#}6Cf!0}_;!0|C@!s+$!0|:>[fhQ<:f`O3SChO3SCi!0|6-!0{sSCdO3Q!0z]'Cj!%Nx2!0z]+7;Q!0ze,NO2!0zV%CkO3SClO1SCmQ!0xZ%7CQ!0vi$Q!0_W%ClQCm!$G?%Cm!%?wICm!0_W8Ck!,5+&!s8$Ck!%?|CCj!%?|0!uq%gO3Q!0^F7!s+$!0^@4CW!0^@3!0]x%7wQ!0[K$Q!0Hz%Ci!tw$iO1SC!-tu&C!-tuX!0Hz-Ci!0Hz6Cn!0HzV!$JKY!0Ht@CQ!|70eQ1\QC!&`c3CO!0F79!0GXW!tB8^!}K7O!0GX;!0F<HC`!0F<+8JQ!0DK$Q!02v@CP!#;f0o!#;f0O!%x]+Cp!#;f6P!#;f,qQCp!#;f$qO4SCrO2QCoQCr!#;f<OO3SCs!us$sO1SCt!zJ't!'dra>QCs!02v6Ct!02v~!02v@CM!y'-!-S:-!%`%%C!,sQ3C7!0-&9C!2&{0!+eO6C!,|N0Cv!xG,C8!x@&w!x@7!,|D,CxQC!-;C$CxO4SCyO2QCvQCy!x@=7O3SCz!0/_5!01ZT!vNDG!|S77O1SC{!vV;|!sS1z!01Z7!00>HCJ!/$R5Q!/sU%C7QC{!{3'{O2SC}!{6V!/sU-C7!/sU6C{!/sU+C~!$wg]!$t,>!#Uc$!#_K/qO1SD0!/sU&D!#5E,D!$3G0_!wp$!#X=7aO1SD2f8O4SD!1`s6D!#_{-x!/sU5D!/d82!/r9ABwQD2!%zY&!#\\&!%zYZ!#cIC!#c:,!%zY$D5!#O~+D!%-z$OQBlQ!#b3KD5!}n%D7Q!#b3-D7!#b3+D8!#b3$D8!}Y;SD9!#b6d!yA<!uN/!#eN?D!/yX3Bff7O4SD:!#OLA1QD9!#iE'!y$3:!y$3!/p\@!s+$!,O:-BO!+Ts61KQB;!/pV8D;Q!%ze4!#s,%!+Tw@!#_[$!/pV~!/pV%!#c1BC!+x?3B!/pV$D!&#+6D!%~\2!s74!/oX\B}QC3!#cY4!#cjM!#ZF5!}>&!wz/=!#Q>$D1!x&0B!/oX1CM!#c#tCA!#_$hCI!#]TQ!#TS90!/oX0D!%~|%C!22q0C<!#TP3CQ!s9$!/o>~!/o>&C!'bl3CW!/lu9!/n@mCbO1SD!#fT4]!tI;!/mBQCU!#Rq$!/m#SCbO3Q!/l9'D@!#Rq2hQ4RQCiO3SDAO1SDBQ!/jp%9`Q!/i<$Q!/\s%DAQD!-}V&DB!#RTIDB!/\s5Cn!/\s,Ci!#<ECD@!#RO0!uO$D?O3Q!/\,HC_!#7M,!/[e%9hQ!/Yt$Q!/H2%CSQC!/_J&C^!#JoW!/H2-CS!/H26C^!/H2~!/H2FCu!#H&OC|!/H2ID>!#F^6!/E%%!#F^$C}O;Q!#EM&!/E%~!/E%1!#EFBB!/E%3Ba!#E>$!09m5QD!/Bt2!/CeTD1QD4!#EfM!#Jg/D=!/Ce+:6Q!/At$Q!/02%BaQD!&Lh&D!&LhX!/02-Ba!/026D2!/02~!/02@!#Aw$!#J{/SO1SDD!/02&DE!x[-D!x[0\!x[$!25^3BHf5O4SDF!x[7F!#@M2!s73!+thT!u9+!tyD!#eb3BI!ty%!$>?6D!$;G2!s74!/,R~!/,RBA}!#G3$AxO!$0Y:AmO1SDH!/,R3D!+zT-!&Ea%B!2&g3BAf2O4SD!'AQ5!sq,A!#MR0!$WR7!2\T0DJ!$WR6wQ1mQBC!$O'2BO!%=NADK!#Y95Av!#Y9+DLQD!'Bf$DLO4SDMO2QDJQDM!x9-!$1k1F!/,R%!up1!$6h7D!&JK2!/+9?BAQAo!%D<$Al!s1$O6Q1K!w0%2Q7h!$]:%O!/+4/AkO1SDNO3SDO!/+4'Ak!/+4&DN!sc+k!%7~EA|!yrF!$b8$!$`#CcO3SD!%8N$DQO1SDRQ1mQDO!$T98DOf2O2SDSO1SDT!$WZT!t1%U!$_`3D!#w40XQ1\QDO!{43!tv$4SDV!{4?DR!{4DD!'@J0DW!{46DT!x\$0!{442!$W,AD!2uE6D!'@},DYQD!2uE$DYO4SDZO2QDWQD!2uE<!v$$2O4Q!up1!{49!$n$3!/+4@!s+$!/+-4AOf7O2SD[O1SD\!#T~-!#:>;!/+-FA!sv$]!zO3!s=%^Q1mQA_!z86AaO1SD_O5SD`O2SDa!$PGMA\!'zQ3A!/3:0VQ1\QA!'<T3AZ!#@}$b!z+@^!#6:D!2,B0Dc!z+7_!ur$]!$fM9]f:O2SDdO1SD!%T{<SDf!zA&!2-26A!2-2,DhQD!2-2$DhO4SDiO2QDcQD!2-2<!v=$9O4Q!v,1!$VZ7D!-]=2!/&m;Dj!$fM+Aa!$fC_Q!v<%k!$\f9DN!$\QL!/&YFDN!yE%SD!-|v,Acf:O4SDm!yH?!$\IbA~!$\4BD!/1u,5>QDn!$\4+Do!$\4$D!+$4<!uP$;O4Q!u=1!xX9m!#3sIpB!$\4,Da!uH$!xXY!xP2Def!$\4Q!y>%p!#ZL'q!~'-pQDlQ!x,7SD!,W#,D!/7ZD!$nZ$;O2SD!,_;0Dt!$\:8DsO1SDu!$\:?Dv!#9P6!,_\,DwQDv!~5%wO4SDxO2QDtQDx!x[~!x[;MQD_!#^>/De!$\:9Atf<O2SDy!/&Y~KQB3f=O2SDzO1SD{!$\14B;!$[pFD|!yf4!sw$}!$6^&D~!y?-}!#3?/[Q1\QB;!#Hr33f=O4SE0!z56E!#_I,!$[\H;f>O2SE2!z40E3!$[\:BT!$[CBE4!z46E2!z4,E5QE4!z4$E5O4SE6O2QE3QE6!z4;SE7!u}%>O4Q!um1!z78E!#@r0!/&YV!w}+!weD<!we44!we%!2v%5SE9!we=E7!ss%!u[$!2ySDE!2s|3!/&YNDzO!/&YgE2O1SE:!#vs&;f!wu$;!#6K;!sV%<!/&Y&E!$Jl,E!$Jl0!#Tj$T!v|4;f>O4SE>!v|7?!vq0!#wz0!{9/E;!zi&@!zi,E5QE@!zT-A!zT&A!#5b;!zQ'!w_3>!#@\2!/&Y`BTf?O2SEB!}X1C!$[/0Tf2O2SE!/,&%EE!}:7B!}:-FQEE!ud%FO4SEGO2QECQEG!}:=H!wT$O1SEI!u&$!#BW[!$aZ$@O2SEJO!$NB&BV!$Zq0EK!yQ4JO1SEL!/&Y&E!$-#,E!$-#0!/&Y&B`!$ZQ8VO1SENf@O4SEO!y^7PQ!/&J3EO!xD2!/&JJEBO1SEQQ1aQE!/3Y+SERQ!#u]-EK!$ZJ<ByfBO2SE!/,~+Byf5O2SET!sv+!#;OW!/&JQB~fCO2SEUO1SEV!/&J&E!+S~,E!+S~0aQ1\QC6!}y4~fCO4SE!/-t6E!/YI0!$YZ6E!/bu0EZ!{o1~!$YZ+E!2{D6E!/bB,E\QE!2{D$E\O4SE]O2QEZQE!2{D;QB~O3SE^!'gS5E!'lC2!/%L\!vqC19QC6O1SE_!{D7~O1SE`!w%%a!w%7!2SI-9QE^!'ir7Ea!uE3!/$NTB`fAO2SEc!zw,`!$Y`0Ed!$Y`1ESO1SEe!/$N&Ef!|41W!$YV<C9fEO2SEgO1SEh!/$N~!/$N-C>fFO2SEiO1SE!+QO0d!{d$N!#zj3>!/$NYEi!{^1k!$C{0>!$Xc+El!{^7i!{^-mQE!2yQ$EmO4SEnO2QEkQEn!{^<C>O3SEo!-}Q5!/#P_!vQ719QCNO1SEp!{D6C>O1SEq!/#PEEo!/#P7!-~RUC6!-~R%Er!-~R&Es!zv%Eh!#Ky/Ej!$Xc9CR!-~R,<3Q!-}t~!-}t&C!2cD3Ch!-{N9!-|vmCeO1SEt!x%7h!-|v;!-{x^CV!-{x-<9Q!-{@SCeO3Q!-zR'Eu!$'b2jQ4aQCcO3SEvO1SEwQ!-xt%<BQ!-w@$Q!-e>%EvQEw!#y-%Ew!,H6IEw!-e>8CcO!-e>-Cc!$'gCEu!$+a,!uT'EtO3Q!-dPTCN!-dP3<ZQ!-cf%<^Q!-au$Q!-Pl%C!u$%aO1SE!'WN&Ex!#|#W!-Pl-Ca!-Pl6Ex!-Pl~!-PlWE!14]0c!}6$!+br3C9!-Pln!tB7Eq!}/79O1SEy!-Pl_Es!-Pl+<oQ!-N{$Q!-=u@Eg!#:O0z!#:O09!$WL+E{!#:O6g!#:O,|QE{!#:O$|O4SE}O2QEzQE}!#:O<9O3SE~Q19QE~O1SF0!zU&F0!zUX!-=u-E~!-=u6F0!-=u~!-=u@Ef!y--!&3U0`Q1\QB!-Vt3By!-:E9F!#W>0!$WL6E!#ue0F2!#S`,T!x@%F3!x@7!#u',F4QF!'RZ$F4O4SF5O2QF2QF5!#HI<yO3SF6!-=ug!vNCE`!#H$6yO1SF7!vV;!%Rd-9QF6!-=u]Ed!-=u+!'],'Q!-,A%ByQF!,Kd&F7O2SF9!'YPaBy!'YP6F7!-,A+F:!$WLy!#Re$!#U=/BO1SF;!-,A&F<!wp,F;!wp0]!wp$N!wp7TO1SF=f?O4SF!#[p6F!#[p,EI!'XB5F!#Zc2!-,AAEHQF=!$WL&!#Xy&!$WLZ!#__C!#_W,!$WL$F@!#Mj+FA!vz'=Q!#^PKF@!}n&!+R2,E5QFB!#^P+FC!#^P$F!+R2<FD!#^Sd!yA<!uN/!#ak?F=!#5C3<f>O4SFE!#N5A1QFD!#e['!y$3!%xr2!-,ARDu!$WL6DyO1SFF!$RL2F!%xy1!#ty${!$WHE!#\Y$!-,A~!-,A%!#_gBB!#6B3BVf@O4SF!%1s6FIQF!$Rz-000!s711!+H&_EMQEP!#`S0!#`dQ!#X45!}=&!w}/!%2X%F!4s>0EMf0O3SFK!ws,Ef!s9%L!#`DpEY!#\w00!#\wYEb!#[H00!-,AUEcO1SFM!-,A&FN!':y$FOQEe!#S=0!-0X$FP!#S@/Eh!s<%QQ<3Q!-+u~!-+u&C!0=\3CR!-+u~!-+u$CVO1SFR!#I-6RO1SFS!-+uoEj!-+u$FTQ<9Q!-+PSCVO3SFUQ!-'b'FV!#S42gQ4aQCaO3SFWO1SFXQ!-&A%=rQ!-$e$Q!,tD%FWQFX!#@W&X!#S4IFX!,tD5Ex!,tD,C!$m7DFV!#S/0!uR$FRO3SFYQ!,sVNEr!,sV,FZQ<ZQ!,s+%=}Q!,q;$Q!,ad%CNQE!,w&&Ep!${paGQCN!,ad6Ep!,ad~!,adNF!#HePF8!,ad<F[!#QB0FN!,ad$F\!#GG1!,^U%!#GG$F9O;Q!#F6&!'xc~!'xc1!#F/BB!#3l3BT!#F#$!%`15SF^QF!#nL0!%\yVF<QF?!#FR00!,^UKFJ!'4c5Q!,Ms%BTQF=!}z'=O2SF_!{?V!,Ms-BT!,Ms6F=!,Ms+F`!$X>x!,Ms=!#Bm$!$1</yO1SFa!%PQ&Fb!xd-!27f-!%s$&3!xd3Atf<O4SF!3lE6F!,E`00SFd!s:1100Q!,LZT!u<+!t|D!0Jz3A~!t|%e!zb7fQFe!u#3g!s:11!,LZ~!,LZBAbQ1aQDfO!$,l7Ag!%Z}&Fh!v5,AgQAdQAf!uf7!1nf,D_!#J_/!$Oc7dO!#M:/!&vH6DeQ1mQAk!$H]2Du!$WqAF!&vH6Dd!#Y^,lQF!&vH$FlO4SFmO2QFjQF!&vH<Ac!,LZ%!us1!$3K7Af!zS3!,KA>AeQD`!$Wq%_!s1$O6Q1KQAef9O2SFnQ7h!&;2%!$nIBj!xbC!$OZ41KQ19QAZO1SFof8O2SFpO1SFq!ti&!$Lx4FnO1SF!&u7U!t#%s!$On3Fs!|z0!$On$!#q]3!tl$4SFt!#Qd6!sq+!&u^DFn!z71u!z76Fr!ut$c!$On9c!,KAGF!$DV6Fn!zC-wQF!$DV$FwO4SFxO2QFuQF!$DV<!v4$9O4Q!u|1!zC8Ft!zC3!,J$~!,J$UA!$-S$!&BF3S!xn$!4+y%SFy!$_+&L!&KV>!$hJ$FzQA!#vJ8!,FSW!tpA!$<3%SF{!tp'T!&D0AIO1SF|!tx%}!tx<!,EUGAX!,EUc!&Qp%!~j-AJO1SF~!{b$L!$[F6MO1SG0O5SG1O2SG!~^OAY!'$g3AYQFyQF!4Ga?F~!~/DA!&+U0G!$H35QG0!uK$!$d}6D[O1SG4!$Zm<G!%9a%G6!~-6A!&+r,G7QG6!~-$G7O4SG8O2QG3QG!%9v;!{L%6O4!u{2!~-9!&8M2!,EU;G9!$Zm,M!$Zma!v<$:!$Zm9Fo!$ZmL!,EAFFo!|b&G!#JA,ARf!vm$<!y>?!$Zmce!$ZmBG!,@A,5>QG!4Ew,G>!$Zm$G>!xX<!uP$8O4Q!u=1!xX8G!%9<2!,EAGG2!uH$!xXY!xP2G4f!$ZmND\!,EA3D\QG;Q!wzAG4!~:E[!~:1?!#DT6^!$ZM?G@!}m7[!}m-AQG!$Ki$GAO4SGBO2QG?QGB!x;~!x;;MQG0!#a;/G4!$5R3D_!#i2W!&U\C!$`a0f!{}%!0]_GGC!so&!$`T1!~>/!&T4$!/8-3A]f:O4SGD!y?>f!~6?!$`X6!$YJ$At!$YJBG!$O6,DwQGE!$`C+GF!$`C$G!4KS;SGG!uF%;O4Q!u61!xw9D!xw3!,EAS!w-/!$d8,!v>4GG!$b0z!&\s2De!,EAfDsO1SGH!#wd%A!0[p$GI!#Jg;!sV%J!%x}&GK!#3Z,!+L&-!%&n%A!$;~3Akf;O4SGL!z45SG!12+-!#xk2!z+/G!2D3%GN!y\1N!y\-O!y\&O!#>A<k!+JW7GL!wZ2!,D$^Dy!#6D0P!$39/Atf2O2SGQ!uE&R!#6-5Dy!#6-,SQGR!#6-$SO4SGTO2QGPQGT!|8=U!wJ$O1SGV!tx$!#:CX!#x7%mQB3!$W|0G!+TS&D~QE9Q!,Cq3!$`cM!$Vd,!#yu$GQ!t6-!4'v0GW!#y`=mQBTf5O2SGY!sg+!#yj}F!&'l-!$U89J!xt1!$U81V!$U8+G!$U87J!xq-\QG!$U8$G\O4SG]O2QGZQG!$U8=VO3SG^!,BU5!#zms!#N1-G^!,Cq7!#{#gmQB;!$S~0G_!#{-1!#zy$!#zlu!xZ/!$R40!$ZW4!$Qw'G`!xE,E\QG`!$ZB+Ga!$ZB$G!142<B~O3SGb!,Cqi!$X}1Gb!,CqX!#{|-!#{o'FQQ!,CW~!,CW&C!#z<3CN!,CW~1\QF!%wF3Ep!,CWcFTQ!,C<SCRO3Q!,BN'Gc!#9|/FUO1SGdQ!,Ap2Q!,39%FUQGd!#p+%Gd!%SrIGd!,39,FY!,39'CV!#zvCG!&&+&!,39-FSO3Q!,2KBFZQ!,2'%?oQ!,0:$Q!+w1%C>QEq!#zW&q!#zWW!+w1-C>!+w16Eq!+w1]!#xo+!#xa3!+tp:!$EJ-!$j/$!$Jk'G!0j@,F4QGe!$E<+Gf!$E<$Gf!#3C<yO3SGg!~I$gO1SGh!xn'h!vYX!$BF-Gg!$BF6Gh!+tp~!+tp@F<QF!%9G0!$If0!$sl-GY!v~&i!#7C,FQGi!#7C$FO4SGj!$sM$Gj!v~=TO3SGk!+tpg!#{]$!#7D/k!+tp]G_!#{o6!+qy%!#{o$F_O;Q!#z^_!#uD>G!&[x&FbQF!-A{,GV!+qy5!#wEL!#H;$GUQA~!$Ex&!#Ff&!$ExZ!#MBC!#M:,!$Ex$Gl!#?d,m!ug'KQ!#L3Ll!z=&n!#L30n!#L3,o!#L3%!%9c;SGp!#L6d!x-=!uN-!#ON@!$T=3DN!#ON$q!#V\6!v>0Gp!#S9'!u83q!u82!+qyRD^!$Ex3!#|i$!$@q-G!0rq0!#Z0/!$Ep:FGf!%6gp!#Go'D~QE!%1g1000!%1xe!t009!#NW0!#NhQ!#Hg5!|,&!vu/!$mh%Fb!v}0D~!vh2<!#NYt!$HI6!#LIV!$H/6!+qyIE!%x'%F;!$DG0L!#b23E!%=l$!+q_~!+q_&C9!#G]36!+q_~1\QEy!#G]3_!+q_iEV!#^?$!+qDSC9O3Q!+pV'Gt!$Cw2cQ4R!$xn$GuO1SGvQ!+o5%@FQ!+mY$Q!+a8%GuQG!2CF&Gv!#GuJv!+a85Eq!+a8,C>!#H#Dt!#H#0!uO$EyO3Q!+`JHFM!#5p,!+`&%@NQ!+^9$Q!+M3%B~QE!3LR&E!3LRX!+M3-B~!+M36E`!+M3~!+M3FF^!#C1OF?!+M3IE=!#B]7[!#B]:!+J`~!+J`'Fd!$<VOFg!+J`IGs!+J`+@]Q!+Ho$Q!+7i%AtQA!,F{&A!,F{X!+7i-At!+7i6A~!+7i~!+7i@!#?&$1OQ!$<`2^QA`!#5B5A!,w~0!s721!+7iW!tR/Fi!$:h0!t1$!$:yK!#B+$!}77!$3\F!$@MEPQ1aQG!&?/+!sD'!$-,$N!+7i3ANQASQAU!#tX=QG!#E-0!$@G7!#zq1w!$-,64Q1mQAZ!$@G3^!$9&AG!15:6D!#{3-yQG!15:$GyO4SGzO2QGwQG!15:<AR!'$|%!up1!$@G8U!xL2!+6P?ATQG1!$@G%L!s1$O!$@G$Tf!ty${Q7h!'[p$!$@GBG9!x\DK!$@G5F|!#kh$|O1SG}!ta&!$2@4G{O1SG~!$@?T!t#$H0!$4g3H0QF{QF}!y`@}!y`DG{!y`0H1!y`7!$74$R!$?p9R!+6PGH2!yl6G{!yl,H3QH!-S?$H3O4SH4O2QH1QH4!yl=T!$4h&}!ylDF}!yl3!+57~!+574AG!vn'!'p?$@O!'[$9PQ1\QA!'EL%!$=k&D!$?]>=!'Rz$FO4SH!+H46H!'$22!+2v?!su$!%yv$:!%z[+O!%z[$fGO1O3SH6Q7q!'r1'!%z@B<!v4=!'t?5!'vZ'SH!'tD$H8O1SH!'tD&H!'tD3H!'tD;H!'tD@H6!w'0H6!w'>!tZ$4QH9O4SH!&M$6H!&LX2!+2SA!s+$!+2M/ZQ1KfC!&z\&!&gY+!+Vh8!'yB'!+Vm>!s2&fF!sV'f0O3SH;fJO8SH<!tR$<Q10fI!+W&+GQH;O!+W&:H<fI!u9'Z!+W&UE!'}9<!'{Y'!1#`4!sK,I!sK+!vf'!#=r=!+4NuA6!'~P5JQ1\f!'tz%O!'~K9A4!up=G!+$'W!tZ=Q19fBO!+$+AA5!w+=F!+$+>!w>%I!#5v9I!#EhY?!w:5!6th$!$f1'!6jA,FO1f5f>O3SH=fFO2SH>!+2Z31f!6~:J{O1SH!6b;4!7ZY%?!ve@!#Eo1!#G|4f!+:,U2W!+9oNH@!tE7!+9oVB!+9oZHA!#LA'!+9oKP!+9o9!6vt~!6vtG1O1Q3<fEQH=!#Bn$!}n<!6vlKO!6iU9!{D0!{&68!{&H!zz<Q!6~[$!{#^!+;[;!z35!+;[;!y3+!+;[MO!+;[9N!y3FK!6}%~2!y3%DQ19QH!6xa&!#6G<C!y8L!#6U%H!#6U9H!#EMB!vn0y!+kY,f;O1f2Q2x!7Mn3!zE,!#Ba$2i!uF&SH!1xT'PQ2v!yt32w!#6YK!sx$!zZ4D!zZ&<!zZy!#6[AM!7H\~!7H\835Q!7HF~!7HF-L!|H:!7`^~!7`^=!t}1HBfAQ2o!|CB@!|CK!v[1O7eQ1FQ2ofCO2g02HISHC!7DB%O6!#>x%C!{s$!7]X&SHDg02ImQ!7Ug-!#V=$!|G'O2Q7h!7Sq$!#LUA2g!uc1!#Kf%!7aS-1O2SHEO1SHF!#Kw%!}_/!sH$QHF!7aSCHE!}_+G!#AT5B!zc%!7aS&HH!7XT6HD!}{K!t<$!7`sH!7]d2HGf@QHH!x^&a!x>T!zV$!-&7$<!#M@-Ff7!7zo$!+Xf';f9f8Q!7yp$!+Xa+!7z$%!+XeV9f?f!76+$O6!74>$!#Pt'!tf'!u7%!#K@,0!#7U'G!#b4BE!#3E02H!yR@6!,/~$SHIO1SH!7~w6!sH$QHJ!8N5'!yR<!7~w'H!7~w6>!#6S$!sw$O3SHLf>O!7GN9?!y}'7!#K1B!yd0!7~w8?!#8a%7!#8a~!#8a:!tW/BQ!7ZU~!7ZUB2U!#8w~!#8w/G!#8w9F!#8wEC!#8w~2O1QHKf<QH!7~^B;!#8wXf;Q19f5!{n&!w4/!7iz&e!{w$!sJ$f=O2QHC!82+$!#8PBE!~74!sn%4O1f<O2!~B@5!~B'MO1SHN!~B6!sH$QHNf;!~BCM!~B+O!~B6=!~B'5!~B%P!uZ$!~B8>!~B'6!~BPM!~B8>!~B&6!~Bzi!};L!8=;'!|>NF!|>:E!|>FB!|>~!|>%Of;QHP!|>B:!|>Z:!{&&!|>?!#<MQ5!8i<%1f<f4f;f9!#{H$!8iP%<!|C'!8ii$7ei2[2HA!}3$[i2\2HF!s2$\f1f0O6i2]1H!w1$]!s+$!,6q/i2^2H!/~H$^i2_2H!/lo$_!s+$!$_R$8!s+$!48L$4i2`2sc!s2$`o").
Qed.

Lemma ag_tail_ctrl sc m p cnt ai k1 k2 :
  KREL RR k1 k2 ->
  forall o st cst, cst = strip st -> strel RR (prun o (ag_tail full_lay st sc m p cnt ai k1)) (ag_tail lay_none cst sc m p cnt ai k2).
Proof. intros HK o st cst ->. unfold ag_tail. cbn [lh_hdr full_lay lay_none]. rewrite <- (strip_hdr_havoc p st). sync.
Qed.

Lemma alloc_group_ctrl rec1 rec2 sc req k1 k2 b1 b2 :
  (forall sc' req' k1' k2' b1' b2', KREL RR k1' k2' -> BREL RR b1' b2' ->
     forall o st cst, cst = strip st -> strel RR (prun o (rec1 st sc' req' k1' b1')) (rec2 cst sc' req' k2' b2')) ->
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR (prun o (alloc_group R1 full_lay rec1 st sc req k1 b1)) (alloc_group R2 lay_none rec2 cst sc req k2 b2).
Proof.
  ltac2:(KReplay.run1z (kr_t_MallocCtrl ()) [] "#+]xp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g002cS10g00=PS11Q11Q10Q11g004?S12p,2R1O1pB1000!s+%S13Q!s?+!s0,i202x3pB1120i212x2!s2$1i222x1!s2$2i232x0!s2$3i241x!s1$4!tA%!tJ+!sz&2!tE34!s?,g02KRS15g00<8S16Q11!s@%3S17!tR%!tL%!tF%!t@%!t;'!t8&g00W_S18Q!u\:9!t\$8!t\;:!u{42O1!t''3Q!t|+!sF0g00e;S1;p,1Op,4pansp,4pupd!u8&!u=%p,2RRf3f2O9g0071S1<!sX5!sU32f1O8S1=p,1O!u1$0g008MS1>Q10f!s3$gS1?f1O1O3S1@g00:^S1AQ!v]$g00=nS1B!t6%2R1O2S1C!t,,g00>NS1D!tV:f3fCf2f;f:f9f7O5O6fBf1!s6$8f6O5O7!vV%i253cst!wQ$5i262!s2&6i271o!s1$7!w-/i283b2'!s?$8i293b1!s3%9i2:3k!s@&:i2;3k!s@&;i2<4req!s4%<i2=3sc!s3%=Q!wA98!vj34f3O9Q!w<G3f2O8!w9,Q!vv%@S1E!s4$?f!y+$0Q!w-'Q!vs/Q!vn=4g02LlS1F!s5$g02NKS1Gf?f3f=f<f;f9O8O6Q!sF%2g02OgS1Hf>f0!sF$:f8O8O7pB0125g02QC!xR%1KS1IQ1I!zg'9Q1:!v3K1f0O9!ua0!uLT3g02RkS1J!s5$Q1G!yJ+8f7f6O9O6Q!sC%2Q1H!yW&!sC%5O9O!y1,125!yN%!yI/i2>2k!~K%>i2?2k!~]%?i2@2ai!s2$@i2A3cn!z3%Ai2B1p!s1$Bi2C1m!s1$Ci2D2sc!s2$Dg02TF!vN$0!#3-2!s9,!~z+!~Q:5TS1K!yaJQ!}w/!w%[V0S1L!s5%:f2!}H'Q!s:%2f:f1!}L1!vo;!vu'E2b!vu%Ei2F2b!vu%F!w/%!w%%!vX%g02WM!yk'!v%5!z#K3f2O9!v#hY8S1M!s5%!u}%4O6Q!s8%2!u{&4!u{I!uu%!uo5f!tm%8g00H5S1N!yB$!uq'f0g00ACS1O!s:,g025gS1Pg02ZVS1Qg02[3S1Rg00V7S1Sg00VUS1Tg00W:S1UO1O1S1VO2S1Wg026DS1Xg02:TS1YQ1Yg029<S1Zg02;1S1[fBO1O2S1\Q1O!~Q$1k1S1]g01bjS1^!s<%Q1PfBQ1Sg02?OS1_Q1T!s%$!t;&`!s,%aO2g02\KS1bfBg02]mS1cf2fBO2S1d!sC$_FS1eg028>S1fQ!s%7g028]O1!s$1S1gg02`cS1hQ!s1$bAS1ig01ohS1j!ti$Q1_!t^+kO2S1lO1Q1dO3Q1\O3n010!s#$20000S1m!sX$UO1!td$c\S1nQ1XQ1YQ1\Q1mO2Q1ZO2Q1WO2O2Q1VQ1m!si01S1oO2S1p!sN$O2S1qQ1B!#5{&!{0,O!s<+O2S1rQ!vw%LS1sg02d9S1tfBf2O2O1S1uQ1n!w5']Q1P!s2+g02eXS1vfBO!wP+!wH'TQ1`O1S1w!up%xO1S1y!u'%XQ1dQ1cg02f6S1zg02gRS1{!t?'Q1X!sp&!u}$!sZ%d!vG3|!v2$S!t4&}Q1o!sO%uO2!tz-^Q1l!sq,!u2$!s\%wO1Q1RO2S1~Q1pO2S20!vn&!sb2V!s],}!sX%21!sX$O2Q1k!sU2g01N\S22O2S23Q!sy%!sJ-23!sq'V!sq&4!sq+!y>%!zy'O1S25Q1o!xJ1!s4M!sa1101S26!t2'_!t2-7!tK%OQ1rg02i4S28Q!~0$iQS29!wq$XfAg02k0S2:!z<&O1S2;!sB$\!y|&!uw$nQ21Q2;!vN&!wf%VQ26!x1%O2g01i3S2<!zK'!w\%Q2;O4Q!s<+26Q!tF&!{X$26!tB+O4S2=!u\2!s70!u\$>g00QcS2?Q!#Gr'1g02lFS2@Q22f0g02m^S2AQ1Xg02o9g030XO2S2BO4S2C!tU$OQ15!sf-O3S2DQ1sg0324S2Eg033VS2FQ1zQ1{fEf5!v2%GO1f1f0O3O1S2HQ!tR20S=S2Ig0355S2JO1Q11fBpB0000O5Q1OQ2Dg036WS2Kf0O1!#;&%1f3Q2GQ10fDf0g00F9S2LQ1IO1O2i2G3st2pB012GfAO5!~2$0g019@S2M!sw%81S2Ng039OS2Of0f1Q2GO4S2PQ!#@J+g00k6S2Qg00lQg03:jg03<N!vA$3=e!t]%!}F+1f0O2i2H1c!tH$HS2Rg00J3S2Sf5g03?GS2Tg03@gS2Uf3!~r-!z8,O1S2V!vT%Wf1O3O2S2XfGf5Q2<Q2MQ11f0Q22O4S2Yf4!#8:'!s/+g01GUS2Zf4!tg,S2[Q2ZQ1Q!s+$!#47-!s%/x!#7i2!yu$S2\!z0$ZQ1[fG!st%]!}M&!t'&^O2Q2[Q2^!#4812_Q22O2Q22Q2_!#7212`fEO9i2I3ridn200112400012112G12I!}z?i2J1r!w%$JO5i2K6neede!sm4A12KS2afDf2g03AGS2b!uw$X!uD$YQ1oQ1\!}[$2:O2S2cO1S2dQ2c!#QZ&!#=i,Q1P!w>%2S2e!z@+2f1Q10fCf0Q!z:+!z3%S2ff@O5S2gQ!#>o1g01a2S2hf1Q!t^3!#60-!#=Z&DQ1aO2Q1bfDQ1cf4fDO2S2iO2Q1eQ1gQ1h!s+$iQ1jfDQ1kO2O1Q2iO3!w|,D!wm%j!#<B32k!#8P-!#<=&2jQ2kO!#<=32k!#3i2j!vZ+!t/%l!|G-Q2Sf3Q2TQ22O1g03BhS2mf2!|u%!umFE!um$S2nQ1bfEQ1cf5fEO2S2o!up8E!up$S2pO1S2qQ2o!uv/E!tm%r!uv5s!uv8rQ2s!uv6s!{%3tQ2r!uy-S2u!sb$tO6O3fEf3g03DGS2v!um%O3S2wQ2tQ2ZQ2t!|N/xfCO9!#5k0Q2Ig02@4S2y!#5f$A!#5f&S2zi2L1gn1!{R'21112L00!|23M3idx!zL$Mi2N3st1!s3$Nf>O5!#8k0f?f1!{#,S2{i2O2mo!t1%O!t1'C00!sg$O!s+$6S2|!#Y4&!{G-2O1f0!|H,2O1Q!#BF4!za$>!uh02Q!#9X+7Q!#8r12Q2IQ!#8h&A!#8h-17Q!#8c/2!#8c$!}3%!#8C$Q2M!sM$P!#Q+,Q!#6Q&Yf4Q2`fDO9!#42R!#4,&!#3{8}fCf2Q!#3S7!us$!#3I&2!#3I&B!#3I-S2~!#:Y%?O5S30!w$3Q!|y+!uC%!|y-f2O3S31fEf3Q!z,&xfB!yu2!vn%!yp&@!yp+32!ykC!yd%!y]&=!y]4>!y]033!yWB34f;f:!#Oh-8Q!#]`$1!#YL%O3S35Q!#Y^'3O!#Y^W5!#7%2f2!#8&2Q1W!#B9&!#3<&F!u;%6!#4N8F!#4N$37Q1bfF!#4N$FO2S38!#4N7F!#4N$39O1S3:Q38O3Q36!#4?33;!#4?636Q3;!#4?43;!#4?13<O2S3=!#LN&3>!#LN:r!uD$sQ1tfF!#C%%3?!#L9:Q1vfFO!uk'y!t%%@Q1XQ38Q1c!#Cq%!sn&Q1XfF!#52,3A!t|$38!u_3B!#JV%3<!sG%?O!#Kc039!sl/C!t_$~Q3=O2S3DO!#KV339Q1VO2S3EQ1PQ21!sP$O!#KN339!#=Y$3FQ!sl%!sE-3F!sa$4!sa'25Q3<!~`?!s4?!sa1101S3GQ!#Jr-Q28!t=$!#Jh&EQ!#Jc-3H!v~$6!x9+I!#Jf+3HO2S3JQ1PQ!vd&VQ3G!#Jg$O2Q!#Jd33HO4S3K!s?,3G!#Jg+36!sb$!#Jg+3L!u?3L!u?3M!#:I2!#7_&2DQ1sQ2EQ!#Iw'If8!uF%N!#Iw,3O!#;23!#8''F!#Im0Q!#Ih33NQ10fH!#BO53PfE!#8B-2DQ2NQ!#IP%3NO4!#@+/XfK!#8N&1!#Gi2Q!#GU+!#Fz,K!zI%QO!#Fz-3R!#Fz$3R!{G3S!#Fz'3S!}^3TfI!#9gpfHf5!#B523<Q36!#@,'S3UO1S3VQ3U!#F\6!#FR4G!w%7WfDO!#6L3Q!#FJKH!#63%XQ1bfHQ1cf7f!{4$Y!#637H!#FM%S3ZQ3Y!#CX-H!wC%[!#6?4\!#6?7[Q3\!#6?5\!w_3]Q3[!#CX-3^O2S3_!#FV:Q!#FQOI!ut&`Q1bfIQ1cf8fIO2S3a!ut8I!ut+bQ3a!ut/!#<M%c!ut5d!ut8cQ3d!ut6d!ut3eQ3c!ut0f!sb$eO6O3fI!#?7$3eQ2ZQ3e!{j/gfG!#F>5!#?G'E!~2'!#?DOB!#?D3Cf4!zP,!#?A4O6!#E_3!#=},2!#=}1!#=n7!#=d,1!#=d$h!wa23:Q3h!#=R9i!#=R:i!wC6i!wC3jO2S3k!#[|'!#GW41!#=O21!wk%l!#=O8!#=9%h!#=9-!sX$Q!#=&&h!u73m!#=&&!#O?$3lO!#=&,!#<r+kO2S3nO!#<r0!#<g+k!#<g33FQ!sV%!#<\7k!#<\'j!#5U>!s4?!sa1101S3o!#<\3!#<2$!#<#%m!#<#&o!#<#'!#;i/o!#;i0oO!#;i-p!tL3p!tL1!#LG=!#;f34!x3%q!#;f+!#Lh<!|W+S3r!sv&!#Lk33qQ!#7L&!#Lk-!#;O+q!#;O'!#Lw&!#;O'3TfHO9S3s!#:9oG!#5u43j!#:90tO1Q3t!#M?HF!#:66ufCO5S3v!#M?4!#:9G!#:/,3!#:/$w!~V3ZQ3wO3Q!#9i6x!#9i:x!~V6x!yR3!#9f-O2!wa/31!#6s&!u$6!#9;+4!#9;$y!u$3bQ3yO3Q!#8u6z!#8u:z!u$6z!#4X2{Q2ZQ3{!sj,fF!#Pn>D!zt,|!#8POA!#8P2Q2~!#8E5!$%7%!$&F>!#Of3!#`j3!#8g+2r!w56!#\u,4fEO2S3}!w522qQ3}O3Q!#\T53~!#\T93~!w56~!w5240O2S41!#8g9!#O85Ef4O2S42O1S43!#O;>EO!#_P&!#O;$44Q1XQ3}!#9$+!sq&5O1S46!#Kl$!#>5+47O2S48O2Q3}!uh249!#9@%40!u'$43O!#OD02p!so/:!#9P%4!s4$;O!#OD32p!#OD$4<!#9[%41!#9[3!sM%2!u?$=Q!sl%!sE-4=!#9f%!sa&25Q40!#5&>!s4?!sa1101S4>!#OD?D!#OD/4?Q1X!z#$!#OD$4@Q!#OD'4?O2S4AQ1PQ!vd&VQ4>O!#OD;4?O4S4B!s?,4>!#:Y+2r!sb$!#:Y+4C!u?3C!|q3!#OAJHf7!uC%D!#:Y91!#:Y7Q!#O>94D!#:V3!#O#/4D!#O#3J!#O#QJ!z+%EO!#O#-4F!#O#$4F!{&3G!#O#'4G!}J3HfH!#O#qGf4!#:F240!#h--S4IO1Q4I!#N|E!#;U$!#Ne\G!#Ko$4JQ1bfGQ1cf6fGO2S4KO!#Ko6G!#]r$4LO1S4MQ4KO3Q2]!#5]34N!#5]7]Q4N!#5]44N!w93OQ2]!v'-PO1S4QO2!#NYD3^Q3[Q3]O6O3fH!#L4%]Q2ZQ3]!#:b=1!#:b7!#:_`fBf3!#L1@S4RQ12Q1CO1S4SQ1EQ11Q3}!w_$!#c|6f1!#Lc33!y2,!#Lc22]!x_6!xU&f1!xK24Mf1!x8:T!x8;T!x86T!x83UO2S4V!#LXLGQ1?f6O!#L]$4W!#:q>GO!{#'!#:q%XQ1Xf1!#:p+!sr/Q1XfG!~i/YO2S4ZO2f1!ug3[!#:n&U!#:n$WO!#:n04L!sn/\!#:n&VO2S4]O!#:n34L!#:n%^!#:n&V!#:n64L!#:n%_Q!sl%!#:n-_!#:n&V!#:n'U!#4+>!s4?!sa1101S4`!#:n?F!#:n0aQ1X!ys$!#:n%b!#:n,aO2S4cQ1PQ!vd&VQ4`!#:n=aO4S4d!#:n,`!#:n,]!sb$!#:n,e!u?3e!u?1!#NILJQ1?f9!y|'f!#NNF!#c3'S4g!s{&!#NN34fQ!#bw2!#NN/4f!#NN3L!#:vQL!z4%hO!#:v/i!#:v%i!{23j!#:v+!#Sw1fIO9S4k!#:vZS4l!#bz8!}&&!#:~3U!#7y0mO1Q4m!#OlE!#>g$S4n!#OUZ!#MS$f3!#5H13bf3!#MH84o!#MH94o!#5H5!$9R1!#_<0O!#OJ2J!#OJ:1PfJ!#<x%pQ1bfJf4O!#<n6J!#<n%qO1S4rf4O3Q4E!u95!$$z74EQ4!$$z54!$$z24tQ2ZQ4!$$E,!#a&32!#a&7S4u!#a,bQ1?f5O!#yP-4v!#On6i2P1z!sm$PQ1EQ1OQ4!#4m$!#<#g4OO2S4w!#5:'x!#:XAf1O1!#:I84XQ1XQ4KQ4ZO2Q4K!wo3y!#9c&!t@$zO2!st&O!#9j,!#9Z+wO2S4{O!#9Z0!#9O+w!#9O34_Q!sV%!#9D7w!#9D'O!~R?!s4?S4|!sd1101S4}!#9G3!#8u$!#8j%y!#8j&}!#8j'!#8T/}!#8T0}O!#8T-!#S:1Q!s70101Q!#4HB4QQ4P!#4$9!#3m:3f!~%M!}w&Q1cf9fJO2S50!~%24rQ50!}p951!}p:51!}p55!wS352Q2ZQ52!}p2!}MUS53!vt3!}=:Q1b!s]$Q!$'@'Q45O1S54!$'D;!}EE!}#DQ1tfGf6O2O1S55!}1B1cQ1z!}Y$4Y!z'%!}=356Q!}2$55O2Q!{8757!{8@56!{8&57!{8857!{8057!{8/5!$%f01Q!s70!#@fKf4O1!#@W,!#@4<!sQ%!#@8@!su&4Q!#>`\!};7Q!ymJ!sj$C!yh-6O1S59!yh}!yZFf!yU>:!yUC;!yUA:!yU';!yU9;!yU1;!yU0!$-61Q5<!yUTf4!yPGf4!yK@f4!yF~!yFL1Q48!uW$!y>~!y>=f1!y68=!y6C>!y6A=!y6'>!y69>!y61!#a=/5?!y63?!#3eU?!#MP&f9!#6s$@O1S5A!#3wG5A!#3s@5A!yOJS5B!yRzPQ1Eg03EbQ1rO1S5CQ2FQ46O1Q5C!#3y~!#3y@!#Wn&!#;/$!#4,<D!yuCE!yuAD!yu'E!yu9E!yu1E!yu0F!yu3F!yuQf4!yY/!xPwi2R1l!so$Rf2!$ka$Y7S5GQ18f0O2S5HQ1>Q18f3f0O3!xE'!s8$5!s8%!$DrQ9!#t2N4EQ52O2S5I!#K5&5J!#rXE!}?+K!#^b>JO!#Pi&!$g['50Q1cQ5@Q1XfJ!#DW+!sE$50!yq3L!#Kf%5!sG&KO!#^K1q!#F--PQ1~Q5IO2S5MO!#^H4q!$g-'21!sM$O!#^E4q!#^E$5NQ!si%!sE-5N!#L#%!sa&25Q52!yE1!s4M!sa1!|4$O!#^E?I!#^E/5P!}\$E!#c`'!#^B&5P!uX%!vX&VQ5OO!#^?;5P!$f3-5O!|v,4E!s_$!|v-Q!u63Q!u63R!#r/LMf<!u=%S!$BJ,5T!#r2<J!#U:'5UQ!#r595SQ10fL!$':55VfI!#rL;5SO4S5W!#rO1O!#^WQOO1O2S5XO!#^W-5Y!#^W$5Y!{>3Z!#^W'5Z!vw1S5[fM!#rOqLf9!#]@252Q4E!y+%:O2S5\O1S5]Q5\!$BPHK!w+7^fH!#ri^L!$at'LQ1cf;fLO2S5_O!#\v6L!$at&5_O3Q4h!#R#4`!#R#7hQ5!#fS&!#R#-`!wJ3aQ4h!v<+!x:%b!$B8hM!u\+MQ1cf<fMO2S5c!u\8M!#_T$5dO1Q5c!$B5-M!tb%e!un5f!un75eQ5f!un6f!un3gQ5e!y+-hO1S5i!se$gO6S5jO3fM!#Vw$5gQ2ZQ5g!{U/kfK!#u0>I!}{,l!#UhOF!#`73Gf8!$B>Q!#Yc1!#;'4!s<$R!#>m=!#4N1!#ke/!uQ-m!sU&!#RW4?Q5SO1S5nQ!|9'!#Ef8nO4S5o!#kp1!#4?'5[fL!~~rK!#nN%Q!~`82!$:z7J!~`7pfG!~`2!vt$b!#]R1!yY,5kfJ!#fZ>H!vv,q!yIPE!yI4FQ1?f8!#fZ-!#C38S5Heqo!%2r$Sf1!#Bk+6g00LmQ1I!#C<$rO3!y\$OQ5GQ1O!s;%s!sR$O!#B@/3Q!~h9K!~h+KQ1cf:fKO2S5t!~h8K!#5F'tO3Q3Q!~V5u!#mL7QQ5u!~V6u!vX1!sH&O2!#EE$O!u;6!~a%2S5v!sQ0!#EpQ>!#9N/f1!#E?ENf=!#>i$w!#E?>N!#E?$N!#E?,1cf=fNO2S5x!#L:+!st&Q1XfN!#ES2x!vq3!#j;&!x+8N!x++NQ5x!w{8N!#7e%zO1Q5x!#7e-N!#6-${!x55|!#7e7{Q5|!x56|!#7e2}!u@%wO!#GL05z!#GL3!s|&}O2S5~O2S6!%/_55z!#GW/~O!#GW55z!#GW$61Q6!%/O261!#GW&!sa%25Q5}!#4S>!s4?!sa1101S62!#GW?M!#GW/63Q1XQ5{!#GW363!uX%!x\&VQ6!#GU%!#GW663!#GW-62!#GW+5{!s_$!#GW+64!u62!s70!u6$5!#GWLQf@!u=%6!#GW,67!#GW<N!$:c@8Q66Q10fP!#7l568fM!#GT;66!$:z1QQ2RQ2Sf:Q!%+2'69f!s6$!#GeMS!{w$6!ww$!#?6'6;!#Ge$6!$mS00S6<!#Ge'6!#b]1S6=fQ!#;eqPf=!#Ge3}Q5{!#A_+6>O1S6?Q6>!#GeA7!#<'$O!w=7@fL!#Ge^P!#4?'PQ1cf?fPO2S6AO!#4H6P!#4H$6BO1Q6A!#4H-P!w@%C!#4H36D!#4H66CQ6DO!#4H36D!w\3EQ6C!vN+O1S6FO2S6G!#Gz18!#GzXQ!uq+QQ1cf@fQO2S6H!uq8Q!#<8&6H!un/Q!un%I!un5J!un8IQ6J!un6J!un3KQ6I!un-!s_$KO6O3fQf8Q2wQ6KQ2ZQ6K!{^/LfO!#Gn>M!$=xWJ!#AH2O6!ze,2!#<|6!t~$5!#G8=!#4/1!#G8/M!%%1@8Q1?Q66O1S6MQ!{a'!#G576M!$3|0!#3d-6=fP!~KrOQ1?f=O1Q!~,8!#G21!~,&N!~,7NfK!#G25!{Y+!%%D&8!%%D-!y'-6LfN!#G@>L!xsXI!xs47i2T4HeqbpB112Tf1!#D'54hQ5a!#:{&2S6Og00YQS6P!#D\%!#C5,!#Zx&6Q!#C5>MO!#Rj&!#aN+cQ1cQ5S!#=Q$!#By1c!}K3R!#By%5g!sG$6QO!#A$1d!#aN4vO2S6SO!#@u4d!#@u/vO!#@u6d!#@u%TQ!si%!#@u-T!#@u&!sa%25Q5g!z>?!s4?!sa1101S6U!#@u?L!#@u0V!vj$e!#@u4!uX&!vX&VQ6UO!#@u<V!#@u/U!#@u,e!s_$!#@u,W!u62!s70!u6$XQ1rQ5GQ1rf0O2!yu$rQ6!#iQ%!#3x'!s<$!yc2Pf?!uL%Y!yc?PO!#;F&!yc+6A!#Ii+!sk+ZQ1XfP!yq26A!yq3!$Gf&6!#^]$6Y!yq26B!#Gs66C!sW$S6\O2S6!$Gn56B!y|/6\!y|76B!y|&^Q6!$Gk26!$5}$4!sa'25Q6E!y|\!sa0!wl$_!y|@O!y|1`!w'$C!y|5`!y|&!$Ge&6_!y|>`!y|0_!y|,6C!s_$!y|-a!u63a!u61!#QDWA!#Q55f!$\EMTfC!v,%b!#Hc-c!#Hc<Q!#Hc@;Q6bQ10fS!#9E6dfP!#Hc<b!#Hc9=!#Hc,efVf=!#HcOV!#?t$fO!#Hc/g!#Hc%g!|G3h!#Hc+!$wU01S6ifT!#=>pO6!#@<5f!#x<>!w_2!#@;/P!#@;@;Q1?Q6bO1S6jQ10fR!wg7kfO!#@R<j!#@R1!wS-6ifS!v:r7i2U4Heq!%lz$Uf1!vG'!#6c6SfB!{+%l!#6c>S!#6c$S!#YW0BfSO2S6m!#6l+!st&Q1XfS!#6i2m!yH3nQ!#YW=S!#IK'SQ6mO!#IB6S!#L5%oO1Q6mO3Q6:!#I64p!#I67:Q6pO!#I64!${u1S6q!u1%!%#E/1^Q6o!#8S7:Q6qO2S6rO2S6sO!#8S4o!#8S/r!#8S7o!#8S%tQ!si%!#8S-t!#8S&r!#8S'q!#8S\q!#8S2u!#8S?R!#8S0vQ1XQ6:!#8S4v!uX%!xM&VQ6u!#8S=v!#8S/u!#8S,:!s_$!#8S,w!u63w!u61!sn+f1f0O4O3g00]aS6x!#8e6!%a?$1Q2AQ2BO4S6y!%yH$_;S6z!#3,&1Og00`S!#97,O2S6{!#9<-!s2&fE!sx&2!sx'!#dz&!#9-4UfD!v`%|O1f2!#9-&}!#9-<R!#9-@<Q6|Q10fT!#4E6~fQ!#9-92Q6|!#9-9>Q2TQ2Uf4Q!%`-$!#9:%70fWf>Q2Yf5!#9:6Zf5!#8w,71!#9I5W!sA%!yF$!sP,3O2Q71Q7!}r374!#9I'7!#_51S75fU!#65TS76O8S77i2V1a!vA$V!u4$!#8p$}!#8p<Q!#8p@<Q1?Q6|O1S78Q!#=B2!#8Y,2Q78!#8Y0!vr/75!#;mVS79!#8\$S7:Q11Q77!%i/'Q1CO3Q1E!tZ+O2S7;!|6$!th%?g03FBS7!s7'!tv%1f3!zi&VfE!zi$7=O4S7>O3S7?O1S7@g03F_S7A!s^&!sA%BO4Q7;!$9g<!$Ij2Q1{fWfF!t0%CO1f4f2!{s$7D!wP=S!#rq'7E!wS,2!wS->Q1?Q7CO1Q10fU!{{67FfRO5S7G!wj/f0!#TH/!{q'@!{q&6!{q&S7H!{t%fYf@Q2Yf7!{q97!{G/I!{q6Y!sA%J!{q1KO2Q7IQ7!$;k27L!{q,!%K}1S7MfV!yMU!$>y%B!$Km+!#D_%Q7?O3S7NO1S7!%WT$!x>@7DQ!wO37G!vi4f0O2!{O%!%lH%Q!yR+!z2%2f4Q7CO4O3Q22O4S7P!{w,!u<E!$N',!x$%7N!ws%Q!u7ef!}X%!t_T!{N'7=O1f3!yK$1S7RQ1OQ!#xv'7D!#vq1!|'1YfH!u=%SO1f6f4O3O!#LY>!#:W-Q!#:E8J!#:E%7!#:E'5O3S7TQ1OQ2Df!%%M=W!#9{45!#9{,A!u%&ZfI!u%%UQ10fY!}45fV!#:-75f7Q7UO4S7V!#:17C!}>&9!}>+!#LH%f\fCQ2Yf:!}>9:!|l/X!}>6\!sA%Y!}>1ZO2Q7XQ7Z!}>3[!}>,[!}>3\fZ!}>V8!z:%f!$qt=V!#9t4!wB,2fAQ1?Q7U!#5G$X!%e4/7]!#5J&^fUO5!}N/!|:+2SfA!v|&7!v|&Q!#8`'7VO3O3O2O1fZfA!}u67V!}i&f8!wH98!vv/_!wH6Z!sA%`!wH1aO2Q7_Q7a!wH3b!wH,b!vi1fW!}RCi2W5Heqb!&4n$W!#ct+!}-1XfGO2O1O1f5f3!}n%cQ6PO3Q!#D{9!wq+!}:FQ7T!sW'f0O3S7dfVO8S7e!#?v'fU!x^%Q11fRQ7dO!$Uf9Q7efUO7ei2X2a!#Oy$XO9!~{]I!~{&6!~{+4O3S7f!~s=!zW+O8!z|=U!sK+!uZ&W!#5T&cg00]AS7gO3Q2Kf4O1!#5t/!{M%!#5x02Kf7!#5[bM!u^&:!u^+8!#Hz&f!#5$+D!x{&]fL!#3w$hQ10f\!#5$5Y!#5$78f:Q7hO4S7i!#5$7F!}&&<!#H3/f_fFQ2Yf=!|[9=!|1/j!|[6_O!%>n%!sM,kO2Q7jQ7k!|X3l!|X,l!|X2]!#4wF!#4i,!#49&DQ1?Q7h!#49$[!#BZ6mfX!#46<D!v2&:!#464i!#46']fD!#466i!#46&;!vY9!%n-,S7n!vY6]!sA%o!v\1pO2Q7nQ7p!v\3q!v\,!#T21fZ!#462O7i2Y5Heq!&D[%Y!#4$'2Kf6O1Q6PO3fNfCQ7mQ10fZ!vX7rfXfW!&D31!&Mmbf_!%7M-O6f^!tH/!%K7&fYf3f2!t6'!sE&Q5G!tK,O2S7sO5!tOT3f^f2!tO0]!t52O2O7ef1f0O6!#3N$!ta%!s+$6!s+$7Q!&JmEQ7mQ7rO8S7teQ7tefT!~l'L!~l&9!~l+7O3S7u!~]&\fK!~]%v!{A$vO1S7w!ur&7wO2O;!#47TQ7u!#3m'CQ7vQ!{|%O8!|V+CQ7wQ7rfW!#64+Y!yH1!#63$NQ2Of7f9Q7vO4S7xQ7;Q5GQ7;!#pz&7;Q7i!#pz'!#LZ$!s<$!sa%:f<!u^&_fNO2O1!#W_&!#6ZZP!vl&=!vl+;!tJ/!#6`$!#5d5I!~X&?!#5d0bfIQ2Yf@!~19@!}_/y!~16b!#5d4zO2Q7yQ7z!~-3{!~-,{!~-2`!#5d8O8!#4v:G!uD&=!#4v2!uM$!#4u$`fG!#4u4!%?n$2O4!$@z%!ui4>!uB/|!ui6`!ui5}O2Q7|Q7!%Qr27~!ui,~!#8O4O7i2Z5Heqp!#Ae$Zf1!yX6=f!$j{&bfQ!yX%!#V_'!#_o&fVfcfJ!ud+f1!#OJ$80fA!u\9A!u5-8!#\76c!u\482O2Q81Q8!$_:00S83!u\+8!#\P01S84faf`f\!z|'S!z|&@!z|+>O3S85!xH,J!xH&@!#KN&86f2O3O2S87Q1?Q87O1S88!#3#%88O2O<!#3#U85!|4/87!v^$!vN$84faO9!z9=JQ86!#;}+!wP+2f1O4S89!z=+!wW/!#<4+89!z>'!t8$`O9!#4,&Zi2[1n!s1$[!#RA$!xL$2!|#&B01!|#%C12[f0O1pB212Z!s+$B!#5xY!#B1,7x!#3<7E!wT&;!#3<0^fEQ2Yf<!ys9<!yL/:!ys6^!ys5;O2Q8:Q8!$?128!$?1+8!$?11f\!#3<RCQ7W!#A$,x!wr+\fC!#A$6x!wr':Q7\fY!wr,Yn0112Q01!#{d'!wU%Y!s+$Q!wUWfQ!#UM'4!#UM,@Q7SQ!#Pj&!#G%34f6Q7SO4S8=!x,8B!x,&8!x,1[fBQ2Yf9!x,9!&/T-8>!x,6[!sA%?!x01@O2Q8>Q8@!x03A!x0,!$+;01fY!#G+N!v912f@Q1?Q7S!#G1$W!#JU5T!#G-<@Q7H!xx,8=!xx+Yf@!}l7=!xx'7Q!#aD%!#EU1!#N7%!y-:W!y-?!&@2%7Q7R!#OJ<R!#WH41!v&-=!v&$=O1S8BQ!#nR&!#i{,Q!#{V$!uO+B!uD%!#{d'!uD0!uR4!#a&&OO2g01S1!#a7'6!#cZ+@O3g00Z1S8C!#cl+O6!#ih,8BO4g03G<!s7'7=O4O6i2\6FULL__!vC$\!#T9:7Q79O7ei2]2a!#Ez$]!#T:;!#G6<!#io01Q6y!v-$!#Fg$JO5O6!wJ26yQ7:!#DS+Ui2^2z!tN%^!s+$P!#7M8P12P!xn+U!#7M?!t|==!$/h5Q6X!$/iF6Z!$/[,8D!#Va<M!#uS@7Q6Z!$D/3!$/D0Z!#u<99!$/D+8EfRf9!$/DOR!#3]$F!#3l0G!$/D$8G!#3l2H!#3l+H!#?k2I!$E\r!$/D7!w_3!$/E08!#q%=L!#uS@7Q1?!x>$S8JQ!$F6&!$/-78J!#uS0!w=/8IfO!$/-r!{z%T!#MO%6OQ7gO3fGQ5iQ5hQ!$Sq@6f1Q!$HS5!$SZOO!$-B'OQ1cf>fOO2S8!%h%8O!$Pg&8KO3Q5X!$-H38!%__,!$`j,XQ8LO!$-H38!&@&25X!$&_$!$t>&8M!{z0Sf7!$SB46F!$?~%6O3fPf7Q2wQ6EQ2ZQ6!%ut-8N!$K131!$K1cS8OQ!$MS@6!$MS$M!#<H5JO!$MP4!ug+!$MP&7!$MP/!uU,8NfM!$MP>K!uEYPfIfH!#Z\-1Q!&Nnh!%0h0f2Q22O2S8Q!{0+:f4Q!$9U&!{05!%qB36qQ6:!yC-S8RO2S8S!yF2;!yF/5f0f3!{yHT!{y+TQ1cfCfTO2S8T!{y8T!{y+T!$Yb-T!z4%U!|05V!|078UQ8V!|06V!#7,2WQ8U!un0X!sb$W!{e$Tf;Q2v!u_%O3Q8WQ2ZQ8W!{m/YfR!{m?P!yNK!$YO1Q!x9+2f:f0Q10fQ!#aU58ZfN!{]62hf0Q8RO2!{d2!x,+f1!uT,1!uT,8YfQ!{l?O!$&e'8[!uGD!&-6G!{-21!{-&\!{-+9f3Q!u\6!{-&!z=IR!z=+RQ1cfAf!{B$]!z=8R!z=+]O3Q8F!z-5^!z-8FQ8^!z-6!&la01Q8F!z'0_O!%x/2:!|p/4f0f2Q8R!$>c%6O3!$]]$v!s@%O3Q6qQ2ZQ6!%:0,S8`!x341!x38!zQES8aQ!%wL%8Q8SQ18!#JL9!#7W11Pf!#Yv$S8b!{,+;!%cn&!#4E$S8c!%&N3!$0\0Sf<!v'+!%u+%3fUf<Q2v!s6&f0f4O3S8d!xf9U!xf+UQ1cfDfUO2S8e!xf8U!xf+e!#3}-!vq&f!xu5g!xu8fQ8g!xu6!$Zy1S8hQ2ZQ8h!w}/i!#3P32!#3P7S8j!}2J7!$1]/!yp+!$,%$Q!$/JA!#48+bQ!wq5Q2hf5Q8X!#3i/f1!we$8dQ8hQ!uF&!t{LCQ8QQ!#xW-8b!%#@2f5!yk$f!%EvY!%#+1!#3g%>f8Q10fV!#?85S!#3{88!#3{GW!z;+WQ1cfFfWO2S8k!z;8W!z;+kO3Q72!z+5l!z+772Q8l!z+6!#w~1S8mQ72!#3~/nO2S8o!#4%1?!#4%-9f0f7!u_HX!u_+XQ1cfGfXO2S8p!u_8X!u_+p!|t/X!{h%q!un5r!|t8qQ8r!un6r!un3sQ8q!un0t!sb$sO6O3fXf?Q2v!u_%O3Q8s!}I$!%sL,S8ufV!#6H>T!#=sYf!$?]0f8O1Q!$?E$!#F?4o!#[t2!wn-f9O3O1!u?&!%6M%!uD,8ufU!#3W>S!u4L7!$/_2Pf!$H3$S8v!#zc$Hf=Q7FQ6~fRfQ!#zLrY!#zL0Q7]!#zA'S!#zA6!#z2YX!#z21W!#z2zFQ6~O8S8weQ8wefNf8f7Q1?f7!#|M-7!z@%x!#y`;!uA=!#yG&1f=f7!yo&!'F8,=!t:'!#_y$!$0n28v!#y\%h!~^JV!~^+VQ1cfEfVO2S8y!~^8V!~^+yO3Q6!#<E5!&N976fQ8!&N958!&N91Q6f!#RN1{Q18Q!%X:&Q8of!%X;1Q2hf:!u\HY!u\+YQ1cfHfYO2S8|!u\8Y!u\+|O3Q7J!u\5}!#7u7JQ8}!u\6!%4m1Q7J!u\0!#;UW<!%ZM6!#8\/B!#8\-<f0!vFJ[!vF+[Q1cfJf[O2S8~!vF8[!vF+~O3Q8?!vF490!#8M7?Q90!vF59!#4e1S91Q8?!#8M-92!sb$1O6O3!#n-$v!uP%O3Q91Q2ZQ9!%z%,S93fY!#8M>W!#6?<!%J&8!#7o2!w%+f<O3O1S94!td&Q1?f<O1!ti,93fX!#7r>V!tY>7i2_5Heqo!'Q5$_f1!{e0;!xEHZ!xE+ZQ1cfIfZO2S95!xE8Z!xE'95O3Q7`!xE56!{e8`Q96!xE66!{e3`!{e0Q5rO3!#h}@!{>?1f:Q!y-91!wC-YO9O6S97!#L|&IQ2vf=f2f;O3S98!vo$!#Gr:!xd3D!xd+>O3!$:8$!#p|%!w<4]!w<+]Q1cfLf]O2S99!w<8]!w<+9O3Q7o!w<5:!w<8oQ9:!w<6:!|[3;!|-$!$;V,fZ!'\<$012VfOf\fCQ98!u>9\!u>+\Q1cfKf\O2S9<!u>8\!u>+<O3Q7Y!u>5=!u>8YQ9=!u>6!'I-1S9>!u>$!$/x-9?fZfYfUf>Q!$PB'!y6&!xQ$!|/39>Q7Y!#3^/@!tM$>O6S9AO3S9B!xY&!sr+f=!~?%Cg03HdS9DQ10!t;1!%2_$O3S9!#Af$!'h?$!yI3Q2mf>f3f<!tb4;Q7o!tb-!xF$;O6O3O1O3!#Mw%!tE8Q9AO1S9FO3!tF+!tA11?f>!th%Gf0!sr+!#C]'=!#C]%!s_$9G!{H10O3!sX+!#@i$9EO2Q9Fg03I@!v}&!v],O6!t_$BO1Q8C!tt-9AO3O6Q9C!s=0!vs$6!$08:!#VK09C!z_'9>Q9?!$%n%!#6i%=O1!~%%g03Ji!~6'O6!#xJ?97!t-0!#7a21!#7a0!#BD&_!s+$]!#pY$!#7%&9Q8tO!#ES+!$P?>!#8>$!$<BF<!sV'f0O3S9HfVO8S9I!}f%Q!$P>29HO!$P>:9IfU!u5'!#z|V;!#<0<!$Op+6!#:z<!$Op3_!#;'$701!#;'$V!$$c,_i2`2o2!s2$`!#G`V!#UE18{!#951>!}A/8f0f6Q8nQ72Q8mO6O3!$c5$v!s@%O3Q8mQ2ZQ8!'_B,S9J!#NV31!#NVI!#?=4!to,!#9X,!tr+f8O3O1!tb&!#Px%!tg,9JfT!#?;>R!#?;>!$,2d!u9,!#ia,Q1?f4O1Q!#iO9!#nO'!ud-!#iK+5!ud$!#iM$Q!#bK$!#iR3!#i/FeQ!#e_/!ta%O3S9KQ8C!#_-16Q2h!u'+RO2g02HIf4!s2$!#3HA8a!u~2!#il&2f9Q!#r|%!%Rv&!#_d3!sG'!#gi,!#47$K!#gI%!tc&!#gN+8`fP!x]?N!#UfLef2!#Re14!#Rk6!'}9GQ8OQ8PO9S9LeQ9LefEf=f<!#6E%!#Rn+<O1!$AL=!#D,=fOf<!#~:%8OfIO5O6fN!t,+!s>%PfH!#3e+T!{::T!$;N?!tP=:!xT,1!%ls71!%ls4!$/f05TQ!%yx:4Q5SQ!%ya5!%yR1!$-|&6!$-|+9MfOf6!%lM'!%xMv!%x&F3f1Q!%wk9!%uT34!}I+!%rs%4!%l@+KO9Q!%r@b!#w&2!%qfX!%qC:4Q!%q;8!%q+0!w]2!%q+~!%q+C!wb$!%pmF!wb/f2!wa3JO9Q!%pXb!}S'S!#@N$!#Av+!':R,3fA!#_1-!#aE&8x!#aEU8fFf7!#aE/E!s~2O2!tb+!#?v30!#3;'Si2a2o!s2%a!#;U<!#V&12!wY1!'Pw4!s<$M!zF>3OQ!'4r<1?Q3NO1S9N!'4z@9NO4Q!'4\r!#=/%Q!'GQ7!z?&!'3o5!'DS'!z/$!'1q+3eQ3gfFO9Q!'/dbfB!#=^&!xP+!sw%!%wS0eQ2FQ59O1g03LNQ46O1O6Q1cQ59Q47O2g03N7S9OQ46!s6$O6Q1zQ54!sW$OZQ45!sW%{!yh%4!#DB$Pg03Q@!',#$O6Q1t!sD0Qg03Rl!sD,c!#=s&EO2S9RQ9O!'0E$!#?WA4R!#]+6!#}O0!'1_I9R!#Tk12qQ9R!'1V89S!#T_62rQ9S!#T_5!'O329TO2S9U!%>0'!&X2@9QO1S9V!%E+8!'17$9R!%Dh%9PO1!wi%2Q9!'Pn29WQ1YQ1}Q9T!sG%VO!%Bl,!'0a'9UO2S9XO!%BT0!'0V'9!$2z$!'071!sV%!'0K6!sV&25Q9T!|q?!s4?!sa1101S9Y!&FJ4@!tF$AQ1PQ!ua&VQ9YO!%Aj&!'/X-9Y!&FJ,r!sL$!%AW+9!&8Y1Q!s70!&shOH!#6`%!#YJ$[O!&shE!'#^'!#5A:9[!''t'!#598[!&se3!'/]'4HfG!#<mqF!#3i'!#Z]1T!'-I/9\O1Q9!&/;IE!$$H5B!$7{8!$EWE!'-S+Q!$02%GO2S9!$5C24MQ9]!'%489!$5772]Q9!$5759!$572!&uH,!sg%!#8C/H!'C6;!'E8'!y[&fHO2S9!&<w23ZQ9_!'E=89!&<k73[Q9!&<k59!&<k29aQ2ZQ9a!#dM,E!#N'>C!#N'J!#:R/@!#:R3AQ!#On%!#:R@!#Nn]!+>X2Q2|Q34O9S9beQ9bef7f6f5!#=l&!#Nn'5!}~$:!#BWS!+>Y&1f5Q2|f;!+>l-!#>y'4f:O4O7e!t+`1!'vZ31!'vZ01O1Q1qQ!+$o$Q!+$G;2eQ!+#k4Q!'}C?TUS9c!+HH$0f1Q!'zv'7!'zv$!'s_+CO9Q2z!y:P!'ys3Q2{!y&5!sS$!'s-%!w'91!'yqI!'w1E!'v_OQ9cQ1H!v8DBO9Q!'vNbQ!'v@B!y}^F!xj'fAf5f?f>f=f;!+P=-Q1Hf@!w3&!sF$<f:O8O7ei2b2HApB212bi2c2HF!s2$ci2d2H!#W'$d!$,]$i2e1H!tx$e!~,5i2f2HB!s2$fi2g2HK!s2$gi2h2HR!s2$h!s+$E!s+$F!s+$>!s+$?i2i3req!s3$i!s+$Di2j4rec!#9W$ji2k4rec!v~%ko").
Qed.

Lemma alloc_slot_ctrl fuel : forall sc req k1 k2 b1 b2,
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR (prun o (alloc_slot full_lay fuel st sc req k1 b1)) (alloc_slot lay_none fuel cst sc req k2 b2).
Proof.
  induction fuel as [|f IH]; intros sc req k1 k2 b1 b2 HK HB o st cst ->.
  { cbn [alloc_slot]. sync. }
  pose proof (try_avail_ctrl) as HTA. pose proof (queue_ctrl) as HQ.
  pose proof (alloc_group_ctrl (alloc_slot full_lay f) (alloc_slot lay_none f)) as HG.
  cbn [alloc_slot]. sync.
Qed.

Definition DREL {X1 X2} (XX : O * X1 -> X2 -> Prop) (dec1 : decoder X1) (dec2 : decoder X2) : Prop :=
  forall p k1 k2 b1 b2,
    (forall o m idx, strel XX (prun o (k1 m idx)) (k2 m idx)) ->
    BREL XX b1 b2 ->
    forall o st cst, cst = strip st -> strel XX (prun o (dec1 st p k1 b1)) (dec2 cst p k2 b2).

Lemma dec_slots_drel : DREL RR (@dec_slots R1) (@dec_slots R2).
Proof.
  intros p k1 k2 b1 b2 HK HB o st cst ->. unfold dec_slots. srw.
  destruct (s_slots st !! p) as [[m idx]|]; [apply HK | sync].
Qed.

Lemma free_group_ctrl (dec1 : decoder R1) (dec2 : decoder R2) rec1 rec2 g k1 k2 b1 b2 :
  DREL RR dec1 dec2 ->
  (forall g' i' k1' k2' b1' b2', KREL RR k1' k2' -> BREL RR b1' b2' ->
     forall o st cst, cst = strip st -> strel RR (prun o (rec1 st g' i' k1' b1')) (rec2 cst g' i' k2' b2')) ->
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR (prun o (free_group R1 dec1 rec1 st g k1 b1)) (free_group R2 dec2 rec2 cst g k2 b2).
Proof.
  ltac2:(KReplay.run1z (kr_t_MallocCtrl ()) [] "#$ijp%1p%2p%3p%4p'2g03V0S10p,2R1O1Q!s0%2O1g002cS11g001KS12g00=PS13Q11g03WKS14g004?S15!sb&pB1000!s+%S16Q!s?+!s0,i202x3pB1120i212x2!s2$1i222x1!s2$2i232x0!s2$3i241x!s1$4Q11Q12Q!tO$Q14!sz&2!tE37!s?,g02KRg00<8S18Q13!s=%!tL&!tF%!t@%!t:%!t5'2Q16Q!sn+!u5,!sx$3Xf!s<$!s7$p,2RRf8f7O5!ti'!s`=0e;S19p,1Op,4pansp,4pupdQ14!sx33f2O9g0071S1:!sX5!sU32f1O8S1;p,1O!v;$1g008MS1<Q11f0g008gS1=f1O1O3S1>g00:^S1?Q!v4$g00=nS1@!t6%2R1O2S1A!t,,g00>NS1B!tV:f3fCf2f;f:f9f7O5O6fBf1!s6$8f6O5O7!w`%i253cst!w'$5i262!s2&6i271o!s1$7!x8/i283b2'!s?$8i293b1!s3%9i2:3k!s@&:i2;3k!s@&;i2<2i!s2%<i2=2g!s2%=Q!w>J5f4O9Q!w9G4f3O8!w6,Q!vs%@S1C!s4$=f2O!s>%!w'&Q!vp/Q!vk=4g03ZFS1D!s5%Af?f3f=f<f:O7O6S1EQ!sA%2f@f>f0f=f;f9O7O7pB0125g02TF!zI$!}&-!vn%!s9,!|A+!zf:5TS1F!uyE3f2O8Q!z4/Q1>!ugT3g02V0S1G!s5%:f2!y]'Q!s:%2f:f1!ya1!yZ%!yT%!yO7>2b!~1%>i2?2b!~C%?i2@2k!s>%@i2A2k!s>%Ai2B1m!s1$B!w_A0H5S1H!v|$!vV'g020FS1Ig00DYS1Jf3f=O!vd%ACS1K!sP/1bLS1Lg01bjS1Mg03[dS1NQ1Jf4f>O2S1O!sL$N\S1PO!yU$!v2&>g03]@S1Qg02<OS1RQ1OO1S1Sg02f6S1Tg03^^S1Uf0g03`;S1V!sH$g026DS1Wg01llS1X!s;&0V7S1Yg00W:S1ZO!~M$[g03aYS1\f0Q1KQ11g025gS1]Q1SQ!sS$VUS1^Q!s%'g02?OQ!sd$!s$+S1_O2g03c6S1`Q1Sg01GUS1ag02]mS1bf4Q1SO2S1cQ1[O2f4O3f4n010!s#$20000O2O4S1dO1O2Q11f>f0g00LmS1eQ1@!#6`$O2S1fg01i3S1g!s9%f1g02:TS1hQ!vn%5f?O2S1iO1S1jQ1YQ!u0-!s%=!uC0!s$1S1kO2O4O2O2i2C3st3!|}$Cf;O5fBQ1df0!tY&BQ1Uf2Q1VQ1Jf6f@O2S1lO1S1mQ1WQ1XQ1lO1!ta$!w@&nQ1\f2!w;%Q1]Q1R!sI$S1oQ1_O2S1pQ1`Q1oQ1aQ1bf6Q1oO2Q1nO2f6O3f6!v_5f1f0!#;i&!yX&Bf1Q11fBf0f1O2i2D3st4!u9$DS1qf?O5i2E2mi!s9$E!uR&=O5i2F3idx!s7$F!s+$Bf;O!w{/101g00QcS1rQ!#<R'1g00S=S1sg02@4S1tO1Q13f;pB!tr$5i2G1pn10112400021112G00O6S1uQ15Q1AO1S1vQ1Cg00NmS1wQ1OQ1w!#3c8f1Q!}L/!|H$If0O1Q!}6+!s:$LQ1MQ1Nf1O1Q!|p02f@Q1QQ1R!sA%TQ1Uf0Q1V!s5%WQ1X!s0%!w{,xQ!|8,!w{%!sH%_O2!wt$!s5&aQ1bQ1=f6O1!s:&O2Q1xO2!s;&O3!s/&!{l7y!{l'?f0Q1eQ1fQ!{W,Q!{R$!#9[$!zY+!w~&<O5fCQ1y!zR+C!zR'f3!uG+3!uG1z!zD4!sH%!uG,3!uG/8!uG%3!tq%z!uG%8!uG'8!uG7!zT42fD!zT%C!zT%!zM%f@O5!zD/S1{f>!s9&!z@'<!z@3Q!z;/2Q1sQ!z1'<!z1'S1|!z/6!#;|$BQ!#=L&!ub$S!u^,4O1!#4b%}Q1[O2S1~f4O!v%$1!zKNQ1iO1S20!zO9!~N%2!zS'S22!zV2o!zR,mQ!#37$!z:+pf1!yZ=23!yZEQ1Jf7fAO2S24!yd6S25!yg&23!yg5Q1Jf8fBO2S26O1S27!#5;%26!yu028!#5;4!sW%9!#5;$2:f!yPC!xuH!xRC3Q1c!s+$!x%J!wy3!waQ!yg'oQ1af1!#7Z'O!wx?;!wx$!w;,;!w;327Q!vm12:!t6&29Q1af3Q28O2f8!t6'!vqxi2H1z!sZ$H!{E$OO1S2<g00W_S2=g00Y7S2>Q2=f0O2Q1<Q2=Q20f0O3!w%'!s9$1IQ24O1!s>%!#DfQ9Q!#Bi1f!#8>,1!|m0Jf9fCO2S2?O!|s,@!#;c'C!#8K$Q2?O1S2A!#8O,!s9&B!{<'?!{<1C!#8T12A!{4&D!wU$A!#=I%9Q2AO2Q2CO2f9O3S2Ef9!wY1S2F!xl%G!}f'C!}f@:fD!u;%H!}f$S2IO4O2S2J!#8R'@O5fGQ2G!yT+G!}i/;fEO2S2KO1S2L!uS'K!uS1M!}i6!sW$N!u[&O!u[$N!u[&;Q2NO2Q2MO2f;O3S2Pf;!u[3Q!#@+9G!#8V$G!#8V/D!#8V12RfB!zl2@!#8V?1!#8V-@!#8V&!#?\6!~U3f!#>x1!yB+2!yB%!y:-2BQ!xu12DQ1=Q2E!}3%9!}33S2S!xX%T!xX'Bf0Q!x#-?O5fFQ2T!x#+F!~U&LQ!wY12O!t7$P!t7%;!t75U!#<d9!w4&F!w40C!w43VfA!w42?!#<dL?!w4>7i2I5Heqo!#O+$If1!~n16O1!{`$2f0O2O3!wC$KQ2>Q1Kf0O2S2WQ1<!uz$!~>$2H!~0&!#3K$K!sC0!|<%<fFO2S2X!~[+!#3vW>!#3d/f!#N\+G!#3E%1Jf=fGO2S2YO1S2Z!y:&5Q1VQ!s9%[!|y'Y!|y1\Q1\f5!#3N,Z!|q&]!|q$Z!|q&=Q2ZO2Q2\O2f=O3S2^f=!#996_!yq'G!#3K46!#3K+>fHO2S2`!#>3,S2a!zG+DO5fKQ2_f!#]p%fKQ1Uf7!#3H%?fIO2S2bO1S2c!uM'b!uM1dQ1\f7!#3H0!sW$e!uU&f!uU$e!uU&?Q2eO2Q2dO2f?O3S2gf?!#DuE1fK!{7%K!{70H!{71fF!{42D!{43O6!~S0!xO+2!xO%!x>-2[Q!wy12]!}A$^!}A%=!#=o8h!w\'Ff0Q!w--CO5fJQ2h!w-+J!w-%2cQ!v`12f!t4$gO1S2iQ1=f?!#H5I!v>&J!v>/S2jfG!vA2E!vA2C!vA47i2J4Heqb!}q$Jf1!||3!#9;$!#<P%kg00YQS2lO3f9fF!ur'!zP25!zP&!{{%!zG+m!#EW+nQ11fEf0Q!s;/ofCfB!#\h1!#_abfJf3!tm39!|?,AfKO2S2p!tv0qO2O6fIf0Q!s1$!#_m%fCf3f2!tZ+!sy18!sy,@fJO2S2r!sy0sQ2>!u@,O2S2tO5!#_>TfIf2Q2s!tn$H!tY'!s6$7ef1f0O6!#7L$!u$%!s+$6!s+$7Q!#a4EQ2nQ2oO8S2ueQ2uef>f=!#A~&XO1S2v!|>&4Q1V!s9&w!#3/&X!#3/0xQ1\f4!#5V,v!#3#%yQ1`!s4$aQ1bf<Q2vO2Q2xO2f<O3S2zf<!|x7{!s|%|!}m$!tU,2wQ!t812y!|_$z!}m%<!}m9}!ss%~!sT$KQ!#9t'2]f0O3S30!#9j+2f!s9%!{|%1!v+'rO1S32!tU&8!v+$!s9$3!v+'r!v+034Q1\f8!tr%f!#QK&32!u{&@Q32O2Q34O2f@O3S35O1S36Q1=f@!u8837!#4#$!wd$!tV-33Q!t9335f@!sh78O1O2O1O3i2K5Heqb!#=Q$K!~^,!#8'$`O1S3!#O8%3:Q2lO3S3;!#Sc,\f7Q2gO2S3<O1S3=!s>$!vJ'!tj3f0O4!v0%>!u4@35O2S3?O4S3@!tw%S3AO!#`/$!#U0-!#6S+3<O4S3BO1S3C!tQ5f0!tD%DQ!sm8TQ!s`%EO1S3F!se2f0O2S3G!s`9QQ2eQ3E!tp%H!s`+f0!sU/!~Y%3HO2!sW'FO2g03dSS3I!sg+6!tV$CO1g03OZS3J!tc$O6!u\0=O4g03f;S3K!uq0O6!wP&iO2S3Lg03gbS3M!wb&O6!uG,2e!w7&!se+LO4S3N!yh$3HO3e!u+$!{g'3:g00]AS3OO3S3P!xg1f?O2S3QO1S3R!vT,!xJAf@O2S3SO4S3T!xI'U!xIAQO4S3VO1S3W!t4-DQ!s^8TQ!sQ%XO1S3Y!sV-G!sV9!wW%X!tW%Z!x00U!x03Z!x0,YO2Q!x'&X!x'+WO1Q3J!tO$!w~2RO4Q!wy/Q!wy,!#>4$O2S3[Q3M!vs%!wwA[O4S3\!ww%Z!ww+i2L1bn0112L01!#=s$f0O1pB212K!s+$L!s{&2~Q1=Q2|O1O3eO;!#9}S=!#C,'FQ2|Q2nfC!#r:/FQ2~Q2ofBO5O7!tl%J!#6N&kQ3OO3!#6x+!#6k$3!#=pTAfNQ38f8!#<o%NQ1Uf:!#FH%BfLO2S3]O1S3^!#79%3]!#790_Q1\f:!#5~%3!#d?$!sK$S3`!#7>%BQ3`O2Q3_O2fBO3S3afB!#F<GN!#B|$N!#B|/3bfK!#NP13cfI!#C#1GO4O6fMQ37!uQ+M!uQ%3^Q!u'4=Q3a!#;1$B!#DgI!ti&M!ti1dfJ!ti3e!#H='!ti'FO4O7!#8t'3;!wc>@fMQ3Bf7!u8/9Q1VQ2pO1S3f!#;m&p!wZ1gQ1\f9!wR&!sQ%h!wR&AQ3hO2Q3gO2fAO3S3i!wB:Mf1Q!uF7j!uF86S3kQ1v!~n,3?O1S3l!s4$!#b/8!z%%9Q3fQ3gf0O4f9!zB/;!zB&CfMO2S3mO1S3n!zB'm!uf1of!wk9Of1Q!yE7p!yE8!#d;%S3q!u=-@O1S3r!u=@f0!u0,f2!tU$!t0CsfE!}$3!zU-3a!#?B$t!sr%!{C4!x|,=Q3tO1!sM%!z#4S3ufGfF!#J#$!#^#$!xV6O!{/%O!#P0/L!vP3vQ3pfJfI!#Jt-4!#80%!#H\'3!#K,+3!#K,X5!te+Sf4Q11fSf0f3!te+P!#5u/S!uB$fR!sI0O!$%@$0125fEfR!sG'2!}Z,wQ11fQ!s:1xfOfN!#MHrVf3f6O2O6fUf0!s0$!tg'O!#Lp,f5Q!#L2YUf2f5!t-$T!sr+!#L0j3wQ3xO8S3yeQ3yefJf4!#nD$3O1!#NA+3O1O2!#;?U!z<,Rf3Q3w!w|$!xG,R!t7'3xfNO5O7ef2!uH24!uN7!$46GQ!{2$O9S3zeQ3zeS3{fEf2!#3y$3nQ3oQ1\f;!#:g&mO1S3|!#6;%CQ3|O2Q3oO2fCO3!}\%}!}=$}O1S3~!#@o&~O2O<!v5T2fOQ3}!~+%vfJO5O6fNQ3~!#3Y,!#>F&!~A&i2M2o!v0%MfBfAQ3@Q3r!tT'r!wc=f0fMQ3rf8Q3u!#:/$e!#E7-3l!#BF$!s6+?!#BF&8Q36O2Q3M!#J|%O6i2N6FULL__pB212N!um:3kfLQ3N!#:j'L!#8L,!#:M%=Q3i!yh$!#7r6M!#4V$L!#4V/I!#4V140!#ZX'!#6v&E!uS$!s3$KQ3P!#<[BV!#<[2!to,fA!ti+!#;L;41!#;L0SO1S42Q!#9I/TO1S43Q!#8S@fB!yt$44!#8RE44!#8R<45!#8R7!#7w'Q!{e9fC!tM%6!t-$6O1S47!ym&47!{C\46!{C347!{C=!{=/TQ43!tN'3!{=B43f8Q45!{=642!{=2S!{=,!#U{$!{A&f@O2O6!{6@41fLQ3\!{6@fA!{5-!zZB!#K8B!#JzRfJQ2{f!$H@$!#dg%6Q1V!#W0$48!#Dh&`!#B$/49Q1\f!#fl$1Q3:Q1`Q39!#5T%>Q39O2Q49O2f>O3S4:f>!#I=GJf1Q!#e&HO6fIQ2}!u,+I!u,%48Q!th5=Q4:!#I&$>!#I&IJ!#3I$I!#3I/F!td2D!td2B!wj,J!wj:J!wjZ!#KG$!#}''!#|e2!#vI'1!#vI+1Q!#{U%4!$%C$!#{U82Q!#{<%4<!#jj'!#{<$4;!#sZ%!#{<%3!#v;+3Q!#y{,!#yHF!#m+1!#xY<!u61!#x3$4=O!#x3,!tv-!#x3$4=!tv+F!tv5!#we+!#w2F!x,'Ii2O1a!s1$O!$:a$!#vW&1lO1g00F9Q12O1O3g00]a!x:8!#wn'g00_;!sI%p,1Og00`S!xV-O2!#B70!s2$f9!sg'f0O3S4>f?O8S4?!ta%Q13f>!#@q$Q13f:Q4>O!#EM:4?f>!uM'OO9!z8T8!#~L<!#z>'O6!#zc<>!sK+!vz'!#zl$701!#zl$O!|,-I!s+$M!#7X:!$2w4<!yn1!#pP%j!$??2?!#gl%1iO1S4@Q!$,r,1iO!$<{%!s1&!#58+AQ!$,o04@!$<x%=Q1`!s4$aQ1bf5Q4@O2Q4AO2f5!$2N&5!#gl74BO!$Gz+!$,p72!$?05!$F\$4Bf!$F\4!$8{$!#7F$4!u41!|S$!$,P14O1S4D!u<0D!u<&7Q4DO2Q4CO2f7!u<'7!#6,ICf1Q!$F?$!u%$!$F9,!|~0;!$%2L;!$%2>eQ1}g03N7!$L:%O6!$>p&~Q!$>m$O3g03iI!s:%f4O3O6Q1J!sC&f>O2S4Eg00[W!$O[$!#=WA1u!$?47J!#KC%!$Pz$!zH8NQ4EO!$Ff3>!zM&4EO1S4F!zM/!sU%!x?$!s1%!x?,G!zM3F!$DG'4F!$Ac04FO2Q4G!$D?$4!$D?&4!zR9H!zR'=f!$5D=!{;&f?!u@%!zb3:O5fAQ4H!zb+A!zb+!sb%6O1f@O2S4I!uW,I!uW1J!zp54IO1S4K!u_,K!$IE04KO2Q4JO!$IAE!zu6!$NN%A!#=|/>!{'2<!{'2:!{'M:!{'B!z'9!$\J/!yy+!$\O&ei2P2HF!zn$Pf1f0O6i2Q1H!tl$Q!s+$!t~%!#RJ%i2R2H!#GG$Ri2S2HK!s2$Si2T2HR!s2$Ti2U2HD!s2$U!s+$>!s+$!#9d$@!s+$Ai2V1g!s1$Vi2W4rec!vO%Wi2X4rec1!s4$Xi2Y4d!sB'Yi2Z4d!sB'Zo").
Qed.

Lemma nontrivial_free_ctrl (dec1 : decoder R1) (dec2 : decoder R2) (HD : DREL RR dec1 dec2) fuel :
  forall g i k1 k2 b1 b2,
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR (prun o (nontrivial_free dec1 fuel st g i k1 b1)) (nontrivial_free dec2 fuel cst g i k2 b2).
Proof.
  induction fuel as [|f IH]; intros g i k1 k2 b1 b2 HK HB o st cst ->.
  { cbn [nontrivial_free]. sync. }
  pose proof (free_group_ctrl dec1 dec2 (nontrivial_free dec1 f) (nontrivial_free dec2 f) g) as HG.
  pose proof (activate_group_ctrl) as HA. pose proof (queue_ctrl) as HQ.
  cbn [nontrivial_free]. unfold guard. sync.
Qed.

End CPS.

Section TOP.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Local Notation KREL := (KREL pans pupd).
Local Notation BREL := (BREL pans pupd).

Definition CREL (x : O * (mstate * option (aptr * Z))) (y : mstate * option (aptr * Z)) : Prop :=
  strip (fst (snd x)) = fst y /\ snd (snd x) = snd y.

Lemma malloc_small_ctrl_ctrl {R1 R2} (RR : O * R1 -> R2 -> Prop) n k1 k2 b1 b2 :
  KREL RR k1 k2 -> BREL RR b1 b2 ->
  forall o st cst, cst = strip st ->
  strel RR ((prun pans pupd) o (malloc_small_ctrl full_lay st n k1 b1)) (malloc_small_ctrl lay_none cst n k2 b2).
Proof.
  intros HK HB o st cst ->. pose proof (alloc_slot_ctrl pans pupd RR FUEL) as HS.
  unfold malloc_small_ctrl. sync.
Qed.

Lemma malloc_core_ctrl n : forall o st cst, cst = strip st ->
  strel CREL ((prun pans pupd) o (malloc_core full_lay st n)) (malloc_core lay_none cst n).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MallocCtrl ()) [] "#&mep%1p%2p%3p%4p%5p%6p'2g00=PS10p,1Og002cS11Q11g008MS12Q11f0g008gS13f1O1O3S14g00:@S15Q11Q13f2O!sY&:^S16g00<8S17Q10g00=nS18p,1OQ18!sK%H5S19Q18g001KS1:Q10O2S1;O1S1<O2S1=O2S1>Q1=g03k0S1?g00>NS1@p,1Op,4pansp,4pupdQ1=f4g03lPS1Ag02NKS1Bf3f5O3O6Q!s9$OgS1Cf0!s9$7i203cstpB0120g03moQ1=!s%$?O3Q10!uG$<g004?S1DQ1=O1S1EpB1000!s+%S1FQ1FQ1EQ1Eg00e;S1G!tf7<!t#+f3f2O9g0071S1H!u:8!sO&2f1O8S1I!vM%1!s%$4Q16Q!vk$Q!v2$Q1?Q!v$;3g03oaS1J!sN$Bf2f:f9f7O6O6Q!s;&Cf1f:f8f6O6O7!uN+120i212st!s2$1i221o!s1$2!uq/i232b2!s>$3i242b1!s2$4i252k!s>%5i262k!s>%6i271n!s1$7g041F!uq>O6!y2%W_S1KQ!w83LQ1L!w8%Q!w39K!w32Q!vb`2Y8S1MQ1=f2!v]$4O6Q!s6%1!vX$4!vX1!vR%!vM5!vG%!vA%!v;%!v5%!tI<5g00ACS1N!yq$42mS1Of6O1g044OS1P!u9'=g01i3S1Q!zl%f4g00F9S1RQ!|S%SO4O4S1TQ!sp&2c\S1Ug045iS1Vf6O2S1Wg00QcS1X!s{-2lFS1Yg01N\S1Zg026DS1[Q1[f6g02k0S1\O2g029<S1]!s0$m^S1^Q1[g02o9g030XO2S1_O4S1`!s|$Ng02KRS1a!t5+O3S1bg01bLS1cg0324S1dg033VS1ef5O1Q!tA%7Q1\O2Q1]O2S1ff0O3O1S1gQ!u$00S=S1hg0355S1iO1!s>$!vF,Q!vA+6Q!v4%pB0000O5S1j!v<$bg036WS1kf0O1!sa95!sa&S1l!#4q&19@S1m!sd%81S1ng039OS1of0Q1ff5O4S1p!yI%g02f6S1qf1O!zJ%KQ19Q1:Q1Ef!tz9g00k6S1rg00lQg03:jg03<N!w+$3=ef0O1g00V7S1sg00W:S1tO1O2O1f0O2i281cpB0128S1ug047KS1vf0!t+$mQ10f3Q1ZO4S1wg03`;S1xg00DYS1yg048hS1zQ1wg00LmS1{Q1:f0O2S1|g021_S1}g00J3S1~f0g00NmS20g04:ES21Q1Zg04;dS22!s1$3?GS23g02ZVS24!xC%Q1[f=!xF-25Q1sg02?OS26Q!s%A!u\$!s$&S27!s3,!s7%8O2!sr$0VUS29Q!s%D!su/!s$3S2:O2g04=CS2;Q1sQ27O1S2<g04>fS2=Q1s!sf$g04@HS2>!uq%AjS2?Q1{!y;$m!#:s$2@!w?,4!w?%2AO2f0O2!s$%S2B!s/%i292mr!x$$9f2O3S2CQ1wO2S2Dg04CGS2EQ1wQ2CO2O4S2F!si$1!tX'Q2FO5O2!tL$;!tA$:Q10f0!tA$O2S2GO4O4!|J14DdS2Hf!wa&f;!w^/IO2S2J!}x%!{M$4F<S2K!|3<g04G`S2Lf3f2O2!|?'2M!t@/Q1hQ!}Z@;!s^+N!}]+2On010!s#$20000i2:2ru!vE$:O5S2Pi2;2goi2<1gn10112;00021112<01!sN$;i2=3st3!s3$=!tI97!tI+QO4i2>1xi2?3st1i2@3ridn200112>00012112?12@!tg01!s41i2A1!x;%AO5!#<i&Bf4f6!t?%!tT91f0!#4R%12A!s+$?S2RQ1TO6S2S!t0-1!t>3O6Q1DQ1>O1S2TQ15g03Eb!zG$0!zG$O1S2UQ!#6^%2U!#;U4f1!#8{$Q1Of8!xS:Q13f6O1!vI+V!sY'UQ1Vf!}7$!x\/YQ1Z!yr&8!yr/WQ1^Q1_O4!yu+Q1cQ1df!#8H&9!sT/X!#8H$!y_OQ13!u:%SO4S2YO4S2Z!yg'!t?'!#8><Q13f7!u\-[!#8C$!}{$bQ1nQ1of0Q2X!sN&O4!#86$Q!#81NQ1rQ1uQ!#7?$wQ1xQ1yQ1z!s2$|Q1}Q1~f0Q20Q21Q1ZQ22!s+$3Q!#6F-?!vD/\Q28O2Q2:O2Q!#3X&!#3R-]Q1wO2Q2]O4S2^!#3B2^O5O2Q!#3&4Q!~}$25O2!wq,!~c&!~9QQ13f=!vr-_!~>,`!~>1!~8'!~&;!}{>Q13f9!t3-aO4!}mS!}h3C!{Y&f8Q2RQ2VO6!};@7i2B1l!sk$BQ1O!y]%Ng00Y7S2bQ1Nf0O2S2cQ12!vl$!|y$f0O3!s4$!s:':!s:'!#F1K:!}?%f!#@O99!v1+d!}h0;O2S2e!}k62I!}Y'S2f!}\2Q1ef:O!}a'<!zC/g!#C'%2hQ2O!|wEf:!tf+i!|r9gf:!|m~!|mAB!uP/j!|mBk!#=A%lQ!#=<%k!#=<$m!|x3m!|x@!tH%@!tH/nO2S2o!}5bf@!w0+p!}0'!},lf<!#6g%qO4S2r!}'eBf9f;!|~$d!|~B6!{^+2a!{@&!{62!z}/2h!#4aR;!#3T,s!#4a+t!#9;H:!sd-u!{G:!sN&!{Lv2lQ2kO4S2v!zB3v!zB<!y~cQ13f@!ul-w!z'tQ13f<!t0&S2xO4S2y!#85i9O1!z5&a!#85DC4HeqbpB112Cf1!#7b+9O1g00YQS2zO3g04I?S2{!u='!#7m'Q!#WB$=f9!|T,8!uJ&|O4S2}Q2Yg04JYS2~!t'$1!#@b'!s,$O3!s<$<Q1SQ1SO3S30Q2b!sM,O2!s5$!}P$2S31O4g04K4S32!st+g03FBS33!tM%g03F_S34!tg&Q2}O3S35O3O1Q!sJ'Q2YO3!tH+34!s<&35O3!s4,!sJ%O2eQ1?Q!u>$O2S36eQ36eO8!#:rM9!xn0!v5$37O6Q2ZO7e!x/$C!w=3]AS38O3!#:|%:O2S39Q1NQ!#<_'2e!#<[1!sO$=O2!#<^Q=!#<^+!#Fo9>!#7j,3:!#<<'3;!|p,!#<<'=O1Q2\!#<&%3<!#8#O>!|z'3=!#F`Lf=!s\+>!#4F8\f=!#<g~!#<g?E!vY/?!#<g@3@!#<g$3A!#<g%3@O2O4S3B!#5K13B!#<gEC!tH/CO2S3D!wu,!#<gXC!~4%3EO4S3F!#<jt?!x8+G!#<gf<f>Q2RQ2r!#5X2!#<Y,!uu/!{6/!zxQQ13f>!#8y+3H!#<M'3I!{$12_!zb:!#Js%!zgv3AQ3@O4S3J!y]3J!y];!yAdQ13fC!#:x&3KO4S3L!#<,w?!w<-M!#<&i<O1!yP&y!yP47i2D5Heqb!#j-$D!#;u+UQ1Vf<O2S3NQ!#;v$0]aS3O!u-'!#7,'!#K[$5!#6E+P!#sa$_;S3Q!sT%p!#tl$`S!#7X,O2S3R!#7]+!s0&f=Q3;!#8V'!#7-,<O1Q3:!#7-&S!x';3>!#6h82r!zf83:f<!#6J~!#6J?D!#5$-T!#6J+S3U!#6M7V!#6M%W!#6M&V!#6M$X!{n3X!#V0@jO2S3Y!{xbfB!zf+!#Z]'S3[!{sX3=!{PUS3\O8S3]i2E1a!sn$E!uH,3SQ2`!xo2y!xo:!|0&!#4WvWQ3VO4S3!#Zq23!#Zq;!w]dQ13fB!#3J'!w_,_!w_YH!w_W`!#44$S3a!}H$]Q!#sf+>O3S3bQ15!wS+O2S3c!u5'mQ13!#FP&m!wj&1!#A#%S3dO3S3eO1S3f!#FQ&mQ3dO3O4Q3c!#dd;!#3K,>O1Q2nf2!#3K$g!#3K;M!vW,h!y],2O1Q3H!y]/f0!#3A~!#3A=F!#3A-i!#3A-j!#3A7!#XQ$Q3kO4S3l!zM3l!#36=6Q3TO2S3m!zWfD!#:{,n!w%,o!zZX2w!zZUO7i2F1p!sh$FQ!$/G&Q1qQ3eO1O1S3p!s9$!y`<3gQ!y$7MQ1=f0!xmV!#t+%!{5,!{Z%5Q3CfAO4S3qO3S3r!#tJ$3s!yC,3s!yCA3UQ2;Q2<Q!#uf+Q2>!sC$?Q1{Q!#uQ,!tK36Q3TfBO4O!#z&$!#uf-!yo5tQ3sO2Q3tO4S3u!yo3u!#5>M!vJ82LQ3r!#tc,Q!#4w^!y/BG1m!sT$G!#Oc31!#36$vQ!#Qe-3g!#Qe1!s['@O1Q2jf4O3!#gQ;!#AN-Q!#A<6B!#B5%3C!#B5&f5O3S3w!vR%f1Q3[!zE,5!v]:fA!#F/%xO4S3!#;G03q!#4i~!#4i=I!#4i-z!#4i-{!#4i7|!#p'%!#A%$|!#A%$}!z$3}!#4q=9!tH&G!tH/~O2S40!#5'afG!#<W1!z[YF!#4xU8!xx,_!xxEQ13fA!#6|%S41O4S42!xn'!#5V$!#<c&3qO3O!y#Y!#3V98Q3ifDO4S43O3S4!$&G%45!yU,45!yUG3~!#Vm-!#53Y9Q3~fE!#53H46Q45O2Q46O4S47!z1247!z1>7Q3?!#w>5!#5::44!#5:-!#<DQEO1!zDg42!#5yDH5Heq!$>V%H!#P9+!#5P&?O!#t$&A!|y-48f3O3O1S49Q2zO3Q!#PR5!u\7>!#ea+!#5w&3w!sQ'f0O3Q3xO4S4:O4S4!u<%EQ10Q42!u~%S4<Q10Q!#f`44:Q41Q!#f:-!|%$!s,$O3Q!#f+-AO1O2Q31O4Q!#et,!#eK+!#ej+4:O3S4=!#ej041!#ej64=!#ej-!sJ%!#ej%!ti$O2S4>eQ4>!#ej84;Q42O7ei2I2a!xL%IO9!#9\VA!#Tk&j!#9\'4O3S4?!#G?;y!yy'O8!sJ84<O5S4@!#g'&H!y8&49Q!#fz$kf4O1!#<5/!#4c$!#<91kf7!#<&\E!#<&&i!uL+8!#VN&!#|s:D!}2+!#;i,43!#;i~!#;i=L!|L/A!#e;@4B!#;f-4BO2O4S4C!#4[2C!#4[=<!tE&J!tE/DO!$,,bfJ!#Ic&4E!#e2tF!t'+!#<+G!#;v-n!#;@843!#;@r;Q3zfGO!|b$G!#;=%H!#;=,H!y%G4D!#;=e<Q4DfH!#;=IIQ4HO2Q4IO4S4!#e;24J!y`>:!y`&H!y`/K!#;ONG!#;O]H!#;Oh3n!#;O2O7i2J5Heq!$R}%J!#;A+kf6O1!#:u$!#yA=!#4I&D!#4I&?!#4I'7O3S4LQ3EO4S4MQ3K!#:7/CO!s,'!#:71C!#:7LMO3S4N!#:703K!#:77N!#:7-!sJ%!#:7&MQ3KO2S4OeQ4O!#:78!#7@;Q4LQ3FO8Q3L!#8h&J!v_1!#8l$!zi$7Q3?fCO4S4PQ3cQ2bQ3cf0O!u[$3cQ43!#8f$!#7N'!s<$!sa%:Q4KfFO4S4Q!#93ZH!wh'z!wh+;!t=0bf1!#8d~!#8d=O!|c,!#8aAR!#8a/R!#8a$S!~#3S!~#>?!tB&M!~#/T!#8adM!}Wg!t$8I!#8^'U!#8^8O8!#8E7!#U3$!#8Dg!#As$V!#87%W!#87,W!#87GT!#87^f5!#8&GXQ4WO2Q4XO4S4Y!y%3Y!y%>=!y%&K!y%/Z!#8&NV!#8&]K!#8&%S4[O4S4\!#v{wG!#97'S4]O4O7i2K4HeqppB112Kf1!#3z5=Q4ZfIO4!so'm!$ON%3fF!yiU2A!yK,2A!~yMP!~y7S4^!y]Lf5!yRF_Q2AO2S4`Q2EQ2AQ4_!#3`$a!y]3a!y]>@!u%&N!u%,O2S4b!y]Kf!#S1-S4c!#4,ON!#4,eS4d!xGg4`Q4_O4S4e!v\3e!v\;!vC6!uvQQ13fN!#A[3S4f!u~YgQ4E!t6<J!|Z-hp!$kt,K!#@<$f!$sa&O3S4i!#kR'f3!#71%!$7UK5!wN,2!#7ZKf8!#7L%j!#7L,j!}#MT!#<z8!||K9!tL&k!}#;S4lf5O3S4mQ4j!#=a$4jQ4m!}#%n!yI3n!}#>D!u%&R!}#1o!}#L8f5O2S4p!#7`UfR!}#ZO6!xDO!x4=4lf!yw$q!ve%4qO4S4r!v]3r!}$<!vDO1!#:{[R!}J6s!vIL7!sB$0!|/<4!vi,1!|/M7!za&t!vy-t!|/MS!#>d-u!|2N4j!{z=v!#B@$wQ4t!{z&tQ4w!{z%x!xC3x!{z>C!tt&Q!{z1y!x\L7f4O2S4z!{zWQ!{z\S4{Q2T!#zV+4z!#6'9f1!xb,3!|MEk!xR-k!xRMU!xR/|!#5^V:!#?\?Q!$`,$O3S4}Q4kO2Q4}O4S4~!xY3~!xY>EQ4u!#E{If1!}vZSO!#VwZ!}s&Gf2Q1KQ2bQ1K!#RJ&1Kf!#RI%!x8%!s8$5!$L:Q9!~ZX<!~Z%50!y-,50!y-MX!#;c`=!tL&1!~g<52f9O3S53Q50!~g%50Q53!~g$54!y4254!y4>H!u%&V!~g055!~gL<f9O2S56!~gWV!#;ce!xDE!x4=52Q!$Xh$O3S57!vj%57O4S58!vb38!vb;!vIK13Q5!$sd+!|oSV!|o^i2L5Heqo!#td$Lf1!|\,6Q1|O!#5v-!#sy,f:!vl61!vl4{Q1:f1O2S59!vv&1Q!z]':!z]0:!z]%;f1!vy1;!vy$!$}q11!$}q&5<O4S5=!vS$!$;?%!$3y$~f2!}=BY!#7E,5>!}@W>!}@&?!}@=@f:O3S5AO1S5B!#:&;!za@3Q5?!vs-!%&C$:f3O2S5CQ1}f0Q!tP&4S5Df3!v]1D!v]7!#XX&S5EO4!%77$!$1O$!v]+zQ51!t7&!~P$FQ1}Q5BQ5!x:$GQ5AO4S5HO1S5I!uMcf0!u'1f0!u&$!tj<vf2!tl$!v1$5I!to%JO1S5K!un,HO5S5LO1S5M!tnUf0!tN?!u8$5L!u%%!t%Mf0!sy620!u;$Hf2O!zn$!tvM3!vi4!#3d$!uw&!yA%!y7$!{v&3!{vBZ!{v/N!{vW?!#Xs@;O3S5OO1!zm$Q5OO4O5!vc$!w060!z-$A!z-&P!s7$!v9^!|K,5Cf0!tJ$S5Q!|:3Q!t^2i2M1z!tc$M!#n|>f;!{E6!za-!|[%5FQ5PQ2E!s2$A!#5C$Rf2!tP1RO5O2S5S!}g32!}g+TO4O4S5U!ue9!tD:!}d%V!t<3V!uf%S5WQ5TO4S5X!#pk-Q5SO1Q5W!#on'5TQ5TO3!#ps%5WO!$k-&5TO2!#pwD5UO3S5Y!#pw05X!#pw65Y!#pw-!sJ%!#pw%5UQ5XO2S5ZeQ5Z!#pw7!#\^15XO4O7eQ5Gg02F[!yl'O6Q5Jg00[W!}5&O6!~9'MO2g01S1!~F+6!vz+!#3i-IO5g04KO!s@5HO5O6!wH-GQ5BO4g04M6!s9-A!%GA$~f2Q5@Q!$ub%3g00Z1!s9$f:O3O6i2N6FULL__pB212N!#F\M:!u~1=!t>%!#7<?!#=X3!#=N/!#AF,[!#AF%[O4S5\!#=K2\!#7h$<!|V%!#u%$L!s+$I!#4T$2Q1Kf4Q1RQ1!ul$!$4c52HfGQ4|O2S5]Q10!#tJD9Q55!$]q,!#EpA;f8O2S5^!#EpVU!#BL?S5_O8S5!$TU$!$Y+,!#D-B^O!#D-ZUO!#D-@S5!$Za$:S5bQ10!tX+!$r|-Kf1!$3-22Kf!$H2]=Q2HfLQ5NO2f4O3S5c!u~%f!wZ=?f<O2S5d!wZWY!ux@!$-^,!wF<d!wF\Y!wFBO7i2O5Heqb!%R/$Of1!w%,2!$%WM<Q2HfKQ5>O2f3O3S5e!v^0>f;O2S5f!t[$S5gO4S5h!u[1fO1S5i!sG&j!#8>+5iQ5i!$%{-5i!$%wI5hO3S5k!#7~1j!#7~7k!#7~/j!#7~-hQ5jO2S5leQ5l!$%wR5e!#5A0gO4O8!s91j!#48+O!wC138!$Ak_5c!sQ'!|8%!zO'X!w'&mO4S5nO4S5o!~p-!y`:X!y`&S5pO4S5q!yf%S5rQ!$BI75nQ5p!$/8/!sg$!s,$!$/81X!$/8K5nO3S5s!x?2p!x?8s!x?0p!x?/nQ5pO2S5teQ5t!x?95oQ5qO7ei2P2a!#pL$P!$BIP!xh$!}cE5m!}Q,!$B995rO5!y7+i2Q1bn0112Q01!$r%$f0O1pB212O!s+$Q!uE7`Q5a!sj'!$Db8!#=A:!tb1!#;7$5_!#7[$!#?3$!sE15b!t|,L!#U,$201!#U,$E!t{-Li2R2o!s2%R!#Aa8!#m^hQ13f5!#>Y$u!#mc$5uO4S5!%6?25v!#mcb13Q4p!#7Q+!#lxNeQ2Lf7Q13f4O1O2S5wg04N]!#h}$O6!#B?;4{!#\@N!#m&<4v!tJ'3S5x!#km$5xO4S5y!vE3y!vE<!#kLI5w!#:kYQO!#\;\ef2f0O6!s_%!sO$>!s+$!s2%!~@%2!%hTCQ4dQ4gO9S5zeQ5ze!~T$!#N?>0!#6t+K!#6=%{O4S5|Q4[!#5t/KO!s,'!#5t1K!#5tL|O3S5}!$Q?1[!#5t7}!$Q?/[!#5t-|Q4[O2S5~eQ5~!%8'P!#511{O4O6Q4\!~m'2Q!%p5?Q4EQ4hO8S60eQ60e!#?A&K!$=0%4A!$=0'>O3S61Q1q!%tQ$3!s0&O1S6!#Oa$1Q62O2O:!#7XO6!$=w,2O1!x[$E!#=F$!$JU6!xH&mf2f1O4!$Jam!s~'5f4O4O3S6!%fZ%64!}u,64!#lE@!$2aM!tH66f5!$JQH65Q64O2Q65O4S66!#32166O!$/8L!#HI9Q6!%bZ-Q!$-qXQ4h!#BC+Ki2S2n!s`%S!s+$Gf1f0O2!$>{%F01!$>{$G127!#:N'K!s+$F!ygP4L!$VU0P!$Do~!$Do74Z!$D`@67!$D`-67O2O4S6!#m\268!#q@=;Q3zO!$DNN4U!$7+^!vC8fE!y6&!$D0OQ4P!}lm4QO3S6!$2>%6:!}`-:!woA3{!$&9DH!};A;Q6:O2Q6;O4S6<!x'3<!};<0!};M9!$CIE4]!xG`3L!}Z,J!#Fa9J!#Fa;!}<>?!uZ&!$bc%2p!%2/54Q2jf@O4S6=!}[~!}[:K!}[B>!}[0>!}[%?!xV3?!}[>8Q3i!}[Q!%FT`3Z!$`&N!w`+w!}^96=!}^nPO3S6@!}^&!$B|,6!$HEA3j!}^E5!}^ABQ6AO2Q6BO4S6!$f$26!$f$;!%0Q5!}^<@!%%j/!%0/]!wo1!$lE&!}M:H!}M;f!u-'3vQ!%Ix-1O!%Ix$!x\$!%0J%!xGb6=O3S6D!xG&E!xG-E!};G3C!#s_M3s!xWAFQ6EO2Q6FO4S6G!xW3G!}_>3Q48O!$SaL6D!#AS/@!x^Y_!$xOBe!}E$fO1g03OZ!%5J$6!%<U,Q!%Nr&g03G<!%<k-!#Qr=3]Q3`!yp'E!#W;O!%QJ03P!xw$\!so$A!#W;33PQ3a!#W;+D!#_J%3NQ38O3f8f=Q2R!s%$NQ2s!#Md$!#3q$<Q!$Kgb!#@:64f2O4!#oX;f0!sE&!$Cd&!#Pm>!$V{'<f3f1O4S6HO4S6I!|A-!u-$!sB%J!#Q$/!uE$!s,$!#P-&f1f1!#vD'!sA&!#vH%f1!#vGF6IO3S6K!#Q806J!#Q866K!#Q8-!sJ%!#Q8%6IQ6JO2S6LeQ6L!#Q8P4!vr06H!w,46JO4!#Ud`!&CG+!yM%O9S6MeQ6M!#UdF2qO4S6NQ2x!wR0<O!s,'!#UT1<!#UTK6NO3S6O!wB12x!wB8O!wB/!sJ%!wB'NQ2xO2S6PeQ6P!#UTR2rO6Q2y!#UFJ!|~$O8S6QeQ6Qef<f;Q!%qU%!uw+;O1O2O;!~zQ!%^6&;!~9&N!&Fh/!s}&!sB&sO6!~x+!#:|9D!#EK;!$B\=NQ1EQ39!#B>0!%gq,:!$Ab,!%XO&6R!sO$!#;k$!%0&&9O1Q2I!%Wf%6!%Wf;2i!#C7&!#<T+0O1Q2d!%_N8If9O!%Wf~!%Wf848!#FiAT!%WQ$6U!#Fl&T!#Fl$V!#<32V!#<3=4Q2\O2S6W!vm,!#FoC3G!#Fo_2N!%f#f8f:Q2RQ37!%f#:!yh3!yH/!y2>u!y2:a!y2:Q!$&,%!y7u6UQ6TO4S6!%\j26!%\j;!x593h!wnYs!%dJi8O1!ws%2Z!%dJ4!%tx%!#3V9C!#GTAE!&3''!v}83!%C3$SO4O4S6Y!sY'UQ1Vf7O!&<\7f!&<J9Q1e!%$U$Wf!&<=?2[!yW:V!yW9WQ!$Tp%!#3h~!#3h83:!#3hAZ!#SS$6ZO4S6[!zD3[!#3]@g!#SKO2y!#3Z`Z!zjj5O1f7Q2RQ6Y!&%:BeQ1e!sY&O1S6\g03LN!s4$!#I?<!#F~=!{4'6O1Q!&Vw&Q1W!vO1`!zT-gQ!&T0&!yz'!&Se&!yz'p!yit2Dg04PFS6]Q1BQ!&Mw$3O4S6!%eU26!%eU/2P!x-CQ!x-^!&IOD!vz0!#3094!#30,_!wEF!~s$6\Q!&YP&!{@<V!~o96Y!~o81f!yj'!&5$uDQ6]Q1C!x#/`!x#3`!~5<J!~-72t!}gY[!}gj4O1f6!}g$_!}gF!}GOA!&P~%!&i~%!t>/O3O7ei2T2HA!~I$Ti2U2HS!s2$Uf1f0O6i2V1H!u$$V!s+$!#MF/!s+$7o").
Qed.

Hypothesis Hpans : forall o p c h, 0 <= pans o p c h < 256.

Lemma rd8_prun {R} st p (k : Z -> M R) o :
  exists o' v, (prun pans pupd) o (rd8 st p k) = (prun pans pupd) o' (k v).
Proof.
  unfold rd8. destruct (cell_read _ _) as [v|hint].
  - exists o, v; reflexivity.
  - unfold prun. cbn [eruns psel].
    destruct (peek_answer_ok (pans o p (conc st p) hint)) eqn:E.
    + eexists _, _; reflexivity.
    + exfalso. unfold peek_answer_ok in E. pose proof (Hpans o p (conc st p) hint).
      apply Bool.andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E|apply Z.ltb_ge in E]; lia.
Qed.

Lemma rd16_prun {R} st p (k : Z -> M R) o :
  exists o' v, (prun pans pupd) o (rd16 st p k) = (prun pans pupd) o' (k v).
Proof.
  unfold rd16. destruct (rd8_prun st p (fun b0 => rd8 st (aadd p 1) (fun b1 => k (b0 + 256 * b1))) o) as (o1 & v1 & ->).
  destruct (rd8_prun st (aadd p 1) (fun b1 => k (v1 + 256 * b1)) o1) as (o2 & v2 & ->). eauto.
Qed.

Lemma enframe_read_off_prun {R} st g idx n ctr (k : Z -> M R) o :
  exists o' off, (prun pans pupd) o (enframe_read_off st g idx n ctr k) = (prun pans pupd) o' (k off).
Proof.
  unfold enframe_read_off.
  match goal with |- exists o' off, (prun pans pupd) o (rd8 ?s ?q ?kk) = _ => destruct (rd8_prun s q kk o) as (o1 & b3 & ->) end.
  destruct (negb (b3 =? 0)).
  - match goal with |- exists o' off, (prun pans pupd) o1 (rd16 ?s ?q ?kk) = _ => destruct (rd16_prun s q kk o1) as (o2 & v & ->) end. eauto.
  - eauto.
Qed.

Lemma enframe_at_ptr st g idx n off :
  snd (enframe_at st g idx n off) = slot_of st g idx \/ snd (enframe_at st g idx n off) = aadd (slot_of st g idx) (UNIT * off).
Proof.
  unfold enframe_at, slot_of, slot_start'. destruct (negb (off =? 0)); cbn -[Z.add Z.mul Z.sub get_stride]; auto.
Qed.

Definition MREL (x : O * (mstate * optr)) (y : mstate * option cptr) : Prop :=
  strip (fst (snd x)) = fst y /\
  match snd (snd x), snd y with
  | None, None => True
  | Some p, Some c => fst p = fst c /\ exists off, snd p = snd c + UNIT * off
  | _, _ => False
  end.

Lemma strel_smap_r {E A R1 R2 R3} (RR : R1 -> R2 -> Prop) (SS : R1 -> R3 -> Prop) (f : R2 -> R3)
  (t1 : stree E A R1) (t2 : stree E A R2) :
  strel RR t1 t2 -> (forall a b, RR a b -> SS a (f b)) -> strel SS t1 (smap f t2).
Proof. induction 1; intros; cbn; constructor; auto. Qed.

Lemma strel_steq_l {E A R1 R2} (RR : R1 -> R2 -> Prop) (t1 t1' : stree E A R1) (t2 : stree E A R2) :
  steq t1 t1' -> strel RR t1' t2 -> strel RR t1 t2.
Proof.
  intros H; revert t2; induction H; intros t2 Ht; inversion Ht; subst; constructor; eauto.
Qed.

Theorem malloc_control st n o :
  strel MREL ((prun pans pupd) o (malloc st n)) (cmalloc (strip st) n).
Proof.
  unfold malloc, cmalloc.
  eapply strel_steq_l. { unfold prun. apply eruns_sbind. }
  eapply strel_sbind.
  { apply (malloc_core_ctrl n o (set_tick (N.succ (s_tick st)) st)). reflexivity. }
  intros [o1 [S r]] [S' r'] [HS Hr]; cbn in HS, Hr; subst r' S'.
  destruct r as [[g idx]|].
  - destruct (enframe_read_off_prun S g idx n (c_mmap_counter (ctx S))
               (fun off => let '(st1, p) := enframe_at S g idx n off in ret (havoc p n st1, Some p)) o1) as (o2 & off & E).
    unfold enframe_full. cbn [fst snd]. unfold prun in E |- *. rewrite E.
    destruct (enframe_at S g idx n off) as [st1 p] eqn:Ea. unfold prun, ret; cbn [eruns psel]. constructor.
    split; cbn.
    + rewrite strip_havoc, strip_strip. pose proof (strip_enframe_at S g idx n off) as H1. rewrite Ea in H1. exact H1.
    + rewrite ?get_meta_rec_strip. pose proof (enframe_at_ptr S g idx n off) as Hp. rewrite Ea in Hp.
      unfold slot_of, slot_start', aadd in Hp. cbn [fst snd] in Hp.
      destruct Hp as [-> | ->]; cbn [fst snd]; [split; [reflexivity| exists 0; lia] | split; [reflexivity | exists off; lia]].
  - unfold prun, ret; cbn [eruns psel]. constructor. split; cbn; [rewrite strip_strip; reflexivity | exact I].
Qed.

Definition FREL (x : O * mstate) (y : mstate) : Prop := strip (snd x) = y.

Theorem free_tail_control (dec1 dec2 : decoder mstate) :
  DREL pans pupd (fun x y => strip (snd x) = strip y) dec1 dec2 ->
  forall st g idx o cst, cst = strip st ->
  strel (fun x y => strip (snd x) = strip y) ((prun pans pupd) o (free_tail dec1 st g idx)) (free_tail dec2 cst g idx).
Proof.
  intros HD st g idx o cst ->.
  pose proof (nontrivial_free_ctrl pans pupd (fun x y => strip (snd x) = strip y) dec1 dec2 HD FUEL) as HN.
  unfold free_tail, guard, bad_answer, ret. sync.
  all: cbn; rewrite ?strip_strip; try reflexivity; try solve_eq.
Qed.

Definition hdr_ok (st : mstate) (p : aptr) (c : cptr) : Prop :=
  exists st1 g idx,
    (forall o, (prun pans pupd) o (free_hdr st p) = SRet (o, Some (st1, g, idx)))
    /\ strip st1 = strip st
    /\ (s_slots st) !! c = Some (g, idx)
    /\ (forall o, strel (fun x y => strip (snd x) = strip y)
                        ((prun pans pupd) o (free_tail dec_hdr st1 g idx))
                        (free_tail dec_slots (strip st) g idx)).

Theorem free_control st p c o :
  hdr_ok st p c ->
  strel FREL ((prun pans pupd) o (free st (Some p))) (cfree (strip st) (Some c)).
Proof.
  intros (st1 & g & idx & Hh & Hs & Hc & Ht).
  unfold free, cfree. rewrite s_slots_strip, Hc.
  eapply strel_steq_l. { unfold prun. apply eruns_sbind. }
  unfold prun in Hh, Ht |- *. rewrite Hh. cbn [sbind fst snd].
  change (x__ <-- free_tail dec_slots (strip st) g idx;; ret (strip x__))
    with (smap strip (free_tail dec_slots (strip st) g idx)).
  apply (strel_smap_r _ _ _ _ _ (Ht o)). intros [o1 S] S' HS. exact HS.
Qed.

Lemma free_tail_slots_control st g idx o :
  strel (fun x y => strip (snd x) = strip y)
        ((prun pans pupd) o (free_tail dec_slots st g idx)) (free_tail dec_slots (strip st) g idx).
Proof. apply free_tail_control; [apply dec_slots_drel | reflexivity]. Qed.

Fixpoint follow {R} (t : M R) (ans : list Z) : option R :=
  match t, ans with
  | SRet r, _ => Some r
  | SVis (EUndef _) _, _ => None
  | SVis _ k, a :: ans' => follow (k a) ans'
  | SVis _ _, [] => None
  end.

Inductive reach : mstate -> list aptr -> list cptr -> Prop :=
| reach_init secret res : reach (minit secret res) [] []
| reach_malloc st L C n o ans o' st' p cst c :
    reach st L C ->
    follow ((prun pans pupd) o (malloc st n)) ans = Some (o', (st', Some p)) ->
    follow (cmalloc (strip st) n) ans = Some (cst, Some c) ->
    reach st' (p :: L) (c :: C)
| reach_malloc_null st L C n o ans o' st' cst :
    reach st L C ->
    follow ((prun pans pupd) o (malloc st n)) ans = Some (o', (st', None)) ->
    follow (cmalloc (strip st) n) ans = Some (cst, None) ->
    reach st' L C
| reach_free st L C i p c o ans o' st' :
    reach st L C ->
    nth_error L i = Some p -> nth_error C i = Some c ->
    follow ((prun pans pupd) o (free st (Some p))) ans = Some (o', st') ->
    reach st' (delete i L) (delete i C)
| reach_free_null st L C o ans o' st' :
    reach st L C ->
    follow ((prun pans pupd) o (free st None)) ans = Some (o', st') ->
    reach st' L C.

End TOP.

