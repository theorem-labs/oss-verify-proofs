(* reloc-zl14c *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Export MallocRep.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Export PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocRep () := KReplay.lz_vm "#%MwI99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4Spec6M!s>$6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!v1~c4aptr!w;~oc4meta00!u^<3nat!sE/!w54Z00C;!tosUnpW5Plain:R!tv%Rep7CANSEC15rmrep!w>t!v/&9!t>+9meta_slot!v<25Logic2ex00!wb~oc4are!wb5!tL%3and!sA:2eq00C3!|R%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!xf>N00C!}^&7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!}Y~oc7s_areasK!#30B1C56Stdlib6ZArith6BinInt1Z2le!#4~=Z!s`@t!uS~oc6NSLOTS!#5:~c4aadd!uX<3add!tM~oc8AREA_HDR!tQ=mul!tQ~oc9META_SIZE!tR=pow!y:@2!#48s3Lib5Cells4cell!#;0u!t0,7cell_at!#7{~!#7{$:meta_cellsK!vP~!vP$2!uE~!uE&2wz!#54~c7m_freed!t3~!t3$avail!#?k;4list!z?~ls8!z?$upd!#<@8or!#EI-!#AY62!sEA1!#4r~c8upd_metaC4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_mem!w+x3Mem2wa!#9?~c4conc!#6@;6of_n!#3hu!uT'3le4!#G/~!#G/5;rregions_wf!tI~!tI79rmrep_ctx!tG~!tG7=!tG%globals!w7~!w79!tK$area!tI~!tI8<!un&roup!tJ~!tJ?shadow!tJ~!tJ7:rarea_conc!#V{~c6!|Y%00C!#7n;fs!#H;~oc9s_!~-&!#IJ~c6r_base!u^=sn!#>,~oc;round_up_pg!t7~oc5r_len!#8`<moduloC!#Se7not!z-~oc5rkind!#\,~!xY%kindK!u?~!u?'3!#<Gw8RunConst4ATOP!#GutCommon7RunDraw:atop_range!#aSF1!#9t~!#9t7area_lr_lo!#Jx~!#Jx$5!t6%!|'78eq_ind_rK!#\m:1!tn~!tn&9conc_aadd!#^%/7is_Some!ti:x01!#5O;6length!s`83and01K!#Kg@2I4!#3q%9micromega:ZM!s1';!#4-$!v+$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL5!sOK7!uFN!vfC1!sr66VarMap1t03!sD@2!sD@1I!sD?!wZ75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#RM<uni!t\?4ki!zL%!t|D4K!t|L!su77EnvRing5PExpr!yLF3Op2!wg8!sp23K!urA1!#d|C2!t3E!v?G5!uII5!t<E5!x\<8B!t<&!sH6!|1-CZ!sT$Checker_sou!y9?bool!#W:=!sF%1!t@A=!t@0!sR6!|%&4fi!#DAu!#S?&:!#6u$_le4!#:t~!#:t%wr_in!#Qj~!#Qj<ctx_ex!#E,~oc4mctx!#E+~loc3!#UL~!#UL8?!v`,frame!tM~!tM7C!#Vs/!tQ&!x5~c4optr!{t~!{t&2pw!#KF~c6m_prev!#k/~cell!#e4~!u<%nex!#UR~oc5m!#eQw!#G\4meta_word!#ag~!#ag7area_rep!$$$0decide!s:0:!s:%_re!#m$26Specif7sum!#;F$!#Ke76!#Ke$!sB87f_equal!#:lw4Step8rw!#se$C:!w#}4PImg5psegs!#S~~st6SECRET!|n~oc6a!|n~!|n&8a_nslot!#_A~oc<get_!|p$rec!#5L~cell05!#Ae~!#Ae%zeros!|;}>!|;'!#<B%!#`914Znat5Nat2Z9is_nonneg!#QHJ4!#I&=3Pol!#K'-!$&/53!#J8H!#K'F3!#H%5;ZifyClasses7rew_iff!sMB8or_morph!sNB5mkrel!#5U8iff_sym!w/>7inj!t[:9SatDivModCZ_mod!wW&!s,&!#e>;>pow_po!x-'!#|P74True00!sj<:pow!t6C7div_mo!$2j=div!sC<=mod!tt$bound!sMAneg!sM25!v?$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v6=1!}8x9LiaTuning9zify_done!#Q#;:comparison!wm>7!sL%eK!#Q-?!#[S/3!|OF7!sJF6!#TQD7!z985False!$,4~s:!#5:$siz!#JU~oc8aptr_eqb!#oZ<!$A~%!#7x~!#7x%write!vs~5c!vnx!#;J3=!vs'_refl!#EH;sym!#Z+A2!#hH;4and!wz=3!x??7eqb_neq!sG,N!sG+Nat1N!sd1!sC28!uM'!u1=prod!#l>~!#l>&@!#Ar-_upd!u'<!{&&!#lP8or02I!uCA0!#o;;trans!w1<4of_N!sD34Znat3N!#;~,!sG;!#@P-!u0:!#sX~!#sX6=!#NS'_ext!v585proj2!wR<!z=+!#[V~!#[V6!u/+!#Dg$!#AH@9not!#AqG9and!sO'!y:7iff!~d%!$0O~!$0O6wr_in_oth!#e~7!u9/6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#EADapp!#cX~c4ghdr!#cX~loc8s!$5o~!$5o<>r!tE$!}7+!$#6~!$#66!tL%conc!$7<~!$7<7!uo+!#9P~!#9P$;lr_lo!xP%!u^~!u^7@!xO-!#4W%!#3]59False_in!#_{~!#_{6?r!$=&$!z?'!$;h~c6!t:%!~%~lloc:get!$?P~!$?P<A!vk/!#m9x3Lib5Frame3ivl!t,~5munch!t/~5wmon!$44~!$44%6W_high!xy~!xy78rstatic!#bL~oc;ranges_fre!#ug~!#ug6<ref_reserv!$Zzu!x44?!x4%_disjoint!zW~=!t2'_from!t7~B!#S/'transpor!#>>~!#>>64RCTX!#9h~!#9h7ctx_head!#p3%!w#w3Arr6u64ar!#|2~!#|2%7actives!#4z~!#4z%usage!vQ}5u8!vP~!vP,:unmap_seq!vS~!vS'8bounces!t9~!t9'>ctx_tail!{A~3Arr@!{A%!#3>,!#E''5Lists7ListDef3seq!#O#'!sA%4List!$60&!sE$!sa:ma!${=~oc6!|E%!tm?!tQ~!tQ$5!|^$!wm|?!|]$!wl-!z?~!z?%2b8!vO~oc9!}o+!t5~oc7!}i&!#:9~!#:956RMLOCK!#T3~!#T36RNEED_LOCKS!#~p~cell04!$,j~4PImg:RPAGE!%#r$!#HB~!#HB5RGOT_SSP!#Wq~!#Wq6RSSP_GUARD!#3Qw!$0Y'3CAN!#79~c6g!$xR$!#iv;landC!%AR?;bv_unsign!$~1~loc<g_!#97$_idx!#7ixMem5wr_a!#Xd~oc7cellval!#Xe~loc9cell_rea!$fK~!uD-1!wZ|8bytes_a!#d\~!#d\8!#Z}+!uSx!#O}$?!z1$!#>t}!#Q8,!vh'!t<,".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Definition RCTX : Z := 0x932b0.
Definition RMLOCK : Z := 0x932a8.
Definition RLIBC : Z := 0x93238.
Definition RNEED_LOCKS : Z := 0x9323b.   (* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition RSIZE_CLASSES : Z := 0x1245c.
Definition RDEBRUIJN : Z := 0x1243c.
Definition RSMALL_CNT : Z := 0x124bc.
Definition RMED_CNT : Z := 0x124d7.
Definition RGOT_SSP : Z := 0x21c30.      (* [comment removed for export] *)
Definition RSSP_GUARD : Z := 0x93218.    (* [comment removed for export] *)
Definition RATP : Z := 0x72fb0.          (* [comment removed for export] *)
Definition RERRNO : Z := 0x72f0c.        (* [comment removed for export] *)

Definition rget_meta_entry : Z := 0x19618.
Definition rmalloc_entry : Z := 0x19dd8.      (* [comment removed for export] *)
Definition rfree_entry : Z := 0x1944c.        (* [comment removed for export] *)
Definition ralloc_meta_entry : Z := 0x19b00.
Definition ralloc_slot_entry : Z := 0x1a148.
Definition renframe_entry : Z := 0x1a9ec.
Definition rnontrivial_free_entry : Z := 0x19728.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition rlock_entry : Z := 0x207bc.
Definition runlock_entry : Z := 0x20a44.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ref_reserved : list (Z * Z) := [(0x10000, 0x4000); (0x14000, 0xd000); (0x21000, 0x1000); (0x22000, 0x72000)].

Lemma ref_reserved_plain : ref_reserved = plain_reserved.
Proof. reflexivity. Qed.

Lemma reservedZ_ref : reservedZ psegs = ref_reserved.
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

Section MREP.
Variable st : mstate.
Variable m : word -> option byte.

Definition rsecw : word := wz (SECRET * c_init_done (ctx st)).
Definition rctx_head_cells : list cell :=
  let c := ctx st in
  [C8 rsecw; C4 (wz (c_init_done c)); C4 (wz (c_mmap_counter c));
   C8 (pw st (c_free_meta_head c)); C8 (pw st (c_avail_meta c));
   C8 (wz (c_avail_meta_count c)); C8 (wz (c_avail_meta_area_count c)); C8 (wz (c_meta_alloc_shift c));
   C8 (pw st (c_meta_area_head c)); C8 (pw st (c_meta_area_tail c)); C8 (pw st (c_avail_meta_areas c))].
Lemma rctx_head_cells_tl : tl rctx_head_cells = tl (ctx_head_cells st).
Proof. reflexivity. Qed.


Definition rmrep_ctx : Prop :=
  rw_cells psegs m RCTX rctx_head_cells
  /\ u64arr psegs m (RCTX + 80) (actives st)
  /\ u64arr psegs m (RCTX + 464) (usages st)
  /\ u8arr psegs m (RCTX + 848) (unmap_seqs st)
  /\ u8arr psegs m (RCTX + 880) (bouncess st)
  /\ rw_cells psegs m (RCTX + 912) (ctx_tail_cells st).

Definition rmrep_globals : Prop :=
  rw_cells psegs m RMLOCK [C4 (wz 0)]
  /\ rw_cells psegs m RNEED_LOCKS [C1 (b8 0)]
  /\ rw_cells psegs m RPAGE_SIZE [C8 (wz 4096)]
  /\ rw_cells psegs m RGOT_SSP [C8 (wz RSSP_GUARD)]
  /\ rw_cells psegs m RSSP_GUARD [C8 CAN].

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition rarea_rep (a : aptr) (ar : area) : Prop :=
  rw_cells psegs m (conc st a) [C8 (wz SECRET); C8 (pw st (a_next ar)); C4 (wz (a_nslots ar)); C4 (wz 0)]
  /\ (forall k, 0 <= k < NSLOTS ->
        rw_cells psegs m (conc st a + AREA_HDR + META_SIZE * k)
                 (meta_cells st (get_meta_rec st (aadd a (AREA_HDR + META_SIZE * k)))))
  /\ rw_cells psegs m (conc st a + 4064) [CB 32 (zeros 32)].
Definition rmrep_areas : Prop :=
  forall a ar, (s_areas st) !! a = Some ar -> rarea_rep a ar.

(* [comment removed for export] *)
Definition rgroup_rep (b : aptr) (gh : ghdr) : Prop :=
  exists w8 : byte,
    rw_cells psegs m (conc st b) [C8 (pw st (g_meta gh)); C1 w8]
    /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Definition rmrep_groups : Prop :=
  forall b gh, (s_groups st) !! b = Some gh -> rgroup_rep b gh.

(* [comment removed for export] *)
Definition rshadow_rep (rid : N) (r : region) : Prop :=
  wr_at psegs m (r_base r) (round_up_pg (r_len r))
  /\ forall o v, 0 <= o < round_up_pg (r_len r) ->
       cell_read (get_shadow st rid) o = Known v ->
       bytes_at psegs m (r_base r + o) [b8 v] /\ 0 <= v < 256.
Definition rmrep_shadow : Prop :=
  forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> rshadow_rep rid r.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition rstatics : Prop :=
  s_reserved st = ref_reserved /\ s_atop st = ATOP /\ s_secret st = 0.

Lemma rstatics_reserved : rstatics -> s_reserved st = ref_reserved. Proof. intros (H & _ & _); exact H. Qed.
Lemma rstatics_atop : rstatics -> s_atop st = ATOP. Proof. intros (_ & H & _); exact H. Qed.
Lemma rstatics_secret : rstatics -> s_secret st = 0. Proof. intros (_ & _ & H); exact H. Qed.

Definition rregions_wf : Prop :=
  rstatics
  /\ (forall rid r, (s_regions st) !! rid = Some r ->
        0 < r_base r /\ r_base r mod 4096 = 0 /\ 0 <= r_len r
        /\ r_base r + round_up_pg (r_len r) <= ATOP
        /\ ranges_free ref_reserved (r_base r) (round_up_pg (r_len r)) = true)
  /\ (forall rid1 r1 rid2 r2, (s_regions st) !! rid1 = Some r1 -> (s_regions st) !! rid2 = Some r2 -> rid1 <> rid2 ->
        r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= lr_lo r1)
  (* [comment removed for export] *)
  /\ (forall a ar, (s_areas st) !! a = Some ar ->
        exists r, (s_regions st) !! (fst a) = Some r /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0
                  /\ r_kind r <> RKGroup /\ lr_lo r <= r_base r + snd a)
  /\ (forall b gh, (s_groups st) !! b = Some gh ->
        exists r, (s_regions st) !! (fst b) = Some r /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0).

Definition rmrep : Prop :=
  rregions_wf /\ rmrep_ctx /\ rmrep_globals /\ rmrep_areas /\ rmrep_groups /\ rmrep_shadow.

End MREP.

Lemma rstatics_same : forall st st', s_reserved st' = s_reserved st -> s_atop st' = s_atop st -> s_secret st' = s_secret st ->
  rstatics st -> rstatics st'.
Proof. intros st st' E1 E2 E3 (H1 & H2 & H3). unfold rstatics. rewrite E1, E2, E3. auto. Qed.
Lemma rregions_wf_reserved : forall st, rregions_wf st -> s_reserved st = ref_reserved.
Proof. intros st ((H & _) & _). exact H. Qed.
Lemma rregions_wf_atop : forall st, rregions_wf st -> s_atop st = ATOP.
Proof. intros st ((_ & H & _) & _). exact H. Qed.

(* [comment removed for export] *)
Definition s_statics (st : mstate) : Z * Z * list (Z * Z) := (s_atop st, s_secret st, s_reserved st).
Lemma rregions_wf_restatics : forall st st',
  s_regions st' = s_regions st -> s_areas st' = s_areas st -> s_groups st' = s_groups st -> s_statics st' = s_statics st ->
  rregions_wf st -> rregions_wf st'.
Proof.
  intros st st' ER EA EG EST (RS & WR & DJ & WA & WG). unfold rregions_wf. rewrite ER, EA, EG.
  split; [|split; [exact WR|split; [exact DJ|split; [exact WA|exact WG]]]].
  unfold s_statics in EST. destruct RS as (R1 & R2 & R3). unfold rstatics.
  inversion EST. rewrite R1, R2, R3 in *. auto.
Qed.

(* [comment removed for export] *)
Definition rmrep_W (st : mstate) : list (Z * Z) :=
  (RCTX, RCTX + 928)
  :: map (fun kr : N * region => (r_base (snd kr), r_base (snd kr) + round_up_pg (r_len (snd kr)))) (map_to_list (s_regions st)).

(* [comment removed for export] *)
Lemma rmrep_shadow_read : forall st m rid r o v,
  rmrep st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o < round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v ->
  ov_read_bytes psegs m (wa (r_base r + o)) 1 = Some [b8 v] /\ 0 <= v < 256.
Proof.
  intros st m rid r o v (WF & _ & _ & _ & _ & SH) Hr Hk Ho Hc.
  destruct (SH rid r Hr Hk) as [HW HB]. destruct (HB o v Ho Hc) as [Hm Hv]. split; [|exact Hv].
  rewrite <- (Z.add_0_r (r_base r + o)). apply (bytes_at_read psegs m _ [b8 v] 0 1 Hm); [lia|cbn; lia].
Qed.

(* [comment removed for export] *)
Lemma rmrep_shadow_read2 : forall st m rid r o v0 v1,
  rmrep st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o -> o + 2 <= round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v0 ->
  cell_read (get_shadow st rid) (o + 1) = Known v1 ->
  ov_read_bytes psegs m (wa (r_base r + o)) 2 = Some [b8 v0; b8 v1] /\ 0 <= v0 < 256 /\ 0 <= v1 < 256.
Proof.
  intros st m rid r o v0 v1 MR Hr Hk Ho Ho2 H0 H1.
  pose proof MR as (WF & _ & _ & _ & _ & SH).
  destruct (SH rid r Hr Hk) as [HW HB].
  destruct (HB o v0 ltac:(lia) H0) as [B0 V0]. destruct (HB (o + 1) v1 ltac:(lia) H1) as [B1 V1].
  split; [|split; assumption].
  assert (B : bytes_at psegs m (r_base r + o) ([b8 v0] ++ [b8 v1])).
  { apply bytes_at_app. split; [exact B0|]. cbn [length Z.of_nat Pos.of_succ_nat].
    replace (r_base r + o + 1) with (r_base r + (o + 1)) by lia. exact B1. }
  rewrite <- (Z.add_0_r (r_base r + o)). apply (bytes_at_read psegs m _ _ 0 2 B); [lia|cbn; lia].
Qed.


(* [comment removed for export] *)
Definition rsize_classes_bytes : list byte :=
  Eval vm_compute in (match image_bytes psegs RSIZE_CLASSES 96 with Some bs => bs | None => [] end).

Lemma rsize_classes_ro : forall m, mem_inv psegs m -> ro_cells psegs m RSIZE_CLASSES [CB 96 rsize_classes_bytes].
Proof. intros m MI. apply (ro_cells_image psegs m); [exact MI | vm_compute; reflexivity | unfold RSIZE_CLASSES; lia | unfold RSIZE_CLASSES; cbn; lia]. Qed.

Lemma rsize_classes_read : forall m sc, mem_inv psegs m -> 0 <= sc < 48 ->
  ov_read_bytes psegs m (wa (RSIZE_CLASSES + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).
Proof.
  intros m sc MI Hsc.
  destruct (rsize_classes_ro m MI) as [_ B]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite (bytes_at_read psegs m RSIZE_CLASSES rsize_classes_bytes (2 * sc) 2 B) by (cbn; lia).
  assert (Hn : exists n, sc = Z.of_nat n /\ (n < 48)%nat) by (exists (Z.to_nat sc); split; [lia|lia]).
  destruct Hn as (n & -> & Hn).
  replace (Z.to_nat (2 * Z.of_nat n)) with (2 * n)%nat by lia.
  Ltac solve_bytes := vm_compute; f_equal; repeat first [ reflexivity | apply f_equal2; [apply bv_eq; reflexivity|] ].
  do 48 (destruct n as [|n]; [solve_bytes |]). lia.
Qed.


Lemma rmrep_meta_chunk : forall st m g,
  rmrep st m -> meta_slot st g ->
  rw_cells psegs m (conc st g) (meta_cells st (get_meta_rec st g)).
Proof.
  intros st m g MR (a & ar & k & Ha & Hk & ->).
  pose proof MR as (WF & _ & _ & AR & _ & _).
  destruct (AR a ar Ha) as (_ & SL & _).
  destruct WF as (_ & _ & _ & WA & _). destruct (WA a ar Ha) as (r & Hr & _).
  rewrite conc_aadd by (rewrite Hr; eauto).
  replace (conc st a + (AREA_HDR + META_SIZE * k)) with (conc st a + AREA_HDR + META_SIZE * k) by lia. apply SL. exact Hk.
Qed.

Lemma rmrep_group_read : forall st m b gh,
  rmrep st m -> (s_groups st) !! b = Some gh ->
  ov_read_bytes psegs m (wa (conc st b)) 8 = Some (le8 (pw st (g_meta gh)))
  /\ exists w8 : byte, ov_read_bytes psegs m (wa (conc st b + 8)) 1 = Some [w8] /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Proof.
  intros st m b gh MR Hb. pose proof MR as (_ & _ & _ & _ & GR & _).
  destruct (GR b gh Hb) as (w8 & RW & Hw8). split.
  - rewrite <- (Z.add_0_r (conc st b)). apply (rw_cells_read_at psegs m _ _ 0 (C8 (pw st (g_meta gh))) 8 _ RW); reflexivity.
  - exists w8. split; [|exact Hw8].
    apply (rw_cells_read_at psegs m _ _ 8 (C1 w8) 1 _ RW); reflexivity.
Qed.

Lemma rmrep_area_check_read : forall st m a ar,
  rmrep st m -> (s_areas st) !! a = Some ar ->
  ov_read_bytes psegs m (wa (conc st a)) 8 = Some (le8 (wz SECRET)).
Proof.
  intros st m a ar MR Ha. pose proof MR as (_ & _ & _ & AR & _ & _).
  destruct (AR a ar Ha) as (HD & _ & _).
  rewrite <- (Z.add_0_r (conc st a)). apply (rw_cells_read_at psegs m _ _ 0 (C8 (wz SECRET)) 8 _ HD); reflexivity.
Qed.

Lemma rmrep_ctx_secret_read : forall st m,
  rmrep st m -> ov_read_bytes psegs m (wa RCTX) 8 = Some (le8 (rsecw st)).
Proof.
  intros st m (_ & (HD & _) & _).
  rewrite <- (Z.add_0_r RCTX). apply (rw_cells_read_at psegs m _ _ 0 (C8 (rsecw st)) 8 _ HD); reflexivity.
Qed.

(* [comment removed for export] *)
Lemma rsecw_init : forall st, c_init_done (ctx st) = 1 -> rsecw st = wz SECRET.
Proof. intros st H. unfold rsecw. rewrite H, Z.mul_1_r. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma rreserved_disjoint : forall b n, ranges_free ref_reserved b n = true ->
  (b + n <= 0x10000 \/ 0x14000 <= b) /\ ((b + n <= 0x14000 \/ 0x21000 <= b)
  /\ (b + n <= 0x21000 \/ 0x22000 <= b) /\ (b + n <= 0x22000 \/ 0x94000 <= b)).
Proof.
  intros b n H. unfold ranges_free, ref_reserved in H. cbn [forallb fst snd] in H.
  unfold iv_disjoint in H. rewrite !Bool.andb_true_iff, !Bool.orb_true_iff, !Z.leb_le in H. lia.
Qed.

Lemma rreserved_disjoint1 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  b + n <= 0x10000 \/ 0x94000 <= b.
Proof. intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

Lemma rwr_in_image : forall st rid a len,
  rregions_wf st -> wr_in st rid a len ->
  ((a + len <= 0x21000 \/ 0x22000 <= a) /\ (a + len <= 0x22000 \/ 0x94000 <= a)) /\ 0 <= a /\ a + len <= 2^64.
Proof.
  intros st rid a len (_ & WR & _) (r & Hr & H1 & H2 & H3).
  destruct (WR rid r Hr) as (B0 & _ & L0 & BC & RF). atop_facts.
  destruct (rreserved_disjoint _ _ RF) as [_ D2]. pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r). lia.
Qed.

Lemma rwr_in_other : forall st rid a len rid' r',
  rregions_wf st -> wr_in st rid a len -> (s_regions st) !! rid' = Some r' -> rid' <> rid ->
  a + len <= lr_lo r' \/ r_base r' + round_up_pg (r_len r') <= a.
Proof.
  intros st rid a len rid' r' (_ & _ & DJ & _) (r & Hr & H1 & H2 & H3) Hr' Hne.
  destruct (DJ rid r rid' r' Hr Hr' ltac:(congruence)); lia.
Qed.

(* [comment removed for export] *)
Lemma rarea_lr_lo : forall st a ar r, rregions_wf st -> (s_areas st) !! a = Some ar -> (s_regions st) !! (fst a) = Some r ->
  lr_lo r <= r_base r + snd a.
Proof.
  intros st a ar r (_ & _ & _ & WA & _) Ha Hr. destruct (WA a ar Ha) as (r0 & Hr0 & _ & _ & _ & _ & LO).
  rewrite Hr in Hr0. inversion Hr0; subst. exact LO.
Qed.

(* [comment removed for export] *)
Lemma rregions_disjoint_full : forall st rid1 r1 rid2 r2,
  rregions_wf st -> (s_regions st) !! rid1 = Some r1 -> (s_regions st) !! rid2 = Some r2 -> rid1 <> rid2 ->
  r_kind r1 <> RKBrk -> r_kind r2 <> RKBrk ->
  r_base r1 + round_up_pg (r_len r1) <= r_base r2 \/ r_base r2 + round_up_pg (r_len r2) <= r_base r1.
Proof.
  intros st rid1 r1 rid2 r2 (_ & _ & DJ & _) H1 H2 NE K1 K2.
  pose proof (DJ rid1 r1 rid2 r2 H1 H2 NE) as X. rewrite (lr_lo_nbrk r1 K1), (lr_lo_nbrk r2 K2) in X. exact X.
Qed.

Lemma rregions_disjoint_grp : forall st rid1 r1 rid2 r2,
  rregions_wf st -> (s_regions st) !! rid1 = Some r1 -> (s_regions st) !! rid2 = Some r2 -> rid1 <> rid2 ->
  r_kind r1 = RKGroup ->
  r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= r_base r1.
Proof.
  intros st rid1 r1 rid2 r2 (_ & _ & DJ & _) H1 H2 NE K1.
  pose proof (DJ rid1 r1 rid2 r2 H1 H2 NE) as X. rewrite (lr_lo_group r1 K1) in X. exact X.
Qed.

(* [comment removed for export] *)
Lemma rmrep_ctx_ext : forall st st' m,
  ctx st' = ctx st -> (forall p, conc st' p = conc st p) -> rmrep_ctx st m -> rmrep_ctx st' m.
Proof.
  intros st st' m Hc Hconc H.
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  assert (E1 : rctx_head_cells st' = rctx_head_cells st) by (unfold rctx_head_cells, rsecw; rewrite Hc, !Hpw; reflexivity).
  assert (E2 : actives st' = actives st). { unfold actives. apply map_ext. intros. unfold active. rewrite Hc. apply Hpw. }
  assert (E3 : usages st' = usages st). { unfold usages. apply map_ext. intros. unfold usage. rewrite Hc. reflexivity. }
  assert (E4 : unmap_seqs st' = unmap_seqs st). { unfold unmap_seqs. apply map_ext. intros. unfold unmap_seq. rewrite Hc. reflexivity. }
  assert (E5 : bouncess st' = bouncess st). { unfold bouncess. apply map_ext. intros. unfold bounces. rewrite Hc. reflexivity. }
  assert (E6 : ctx_tail_cells st' = ctx_tail_cells st). { unfold ctx_tail_cells, brk_word. rewrite Hc. destruct (c_brk (ctx st)); rewrite ?Hconc; reflexivity. }
  unfold rmrep_ctx in *. rewrite E1, E2, E3, E4, E5, E6. exact H.
Qed.

Lemma rarea_rep_ext : forall st st' m a ar,
  (forall p, conc st' p = conc st p) ->
  (forall k, 0 <= k < NSLOTS -> get_meta_rec st' (aadd a (AREA_HDR + META_SIZE * k)) = get_meta_rec st (aadd a (AREA_HDR + META_SIZE * k))) ->
  rarea_rep st m a ar -> rarea_rep st' m a ar.
Proof.
  intros st st' m a ar Hconc Hm (H1 & H2 & H3).
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  assert (Hmc : forall mr, meta_cells st' mr = meta_cells st mr) by (intros; unfold meta_cells; rewrite !Hpw; reflexivity).
  unfold rarea_rep. rewrite !Hconc, Hpw. split; [exact H1|]. split; [|exact H3].
  intros k Hk. rewrite Hmc, Hm by exact Hk. apply H2. exact Hk.
Qed.

Lemma rgroup_rep_ext : forall st st' m b gh,
  (forall p, conc st' p = conc st p) -> rgroup_rep st m b gh -> rgroup_rep st' m b gh.
Proof.
  intros st st' m b gh Hconc (w8 & H1 & H2).
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  exists w8. rewrite Hconc, Hpw. auto.
Qed.

Lemma rshadow_rep_ext : forall st st' m rid r,
  get_shadow st' rid = get_shadow st rid -> rshadow_rep st m rid r -> rshadow_rep st' m rid r.
Proof. intros st st' m rid r Hs [H1 H2]. split; [exact H1|]. intros o v Ho Hc. rewrite Hs in Hc. eauto. Qed.

(* [comment removed for export] *)
Lemma rmrep_ctx_frame : forall st m a bs rid,
  rregions_wf st -> wr_in st rid a (Z.of_nat (length bs)) -> rmrep_ctx st m ->
  rmrep_ctx st (write_to_mem m (wa a) bs).
Proof.
  intros st m a bs rid WF WI (H1 & H2 & H3 & H4 & H5 & H6).
  destruct (rwr_in_image st rid a _ WF WI) as (D & A0 & A1).
  assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
  assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
  assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
  assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
  unfold rmrep_ctx. unfold RCTX in *. split; [|split; [|split; [|split; [|split]]]].
  - apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
  - apply u64arr_frame; [exact H2|lia|lia|rewrite L1; cbn; lia].
  - apply u64arr_frame; [exact H3|lia|lia|rewrite L2; cbn; lia].
  - apply u8arr_frame; [exact H4|lia|lia|rewrite L3; cbn; lia].
  - apply u8arr_frame; [exact H5|lia|lia|rewrite L4; cbn; lia].
  - apply rw_cells_frame; [exact H6|lia|lia|cbn; lia].
Qed.

Lemma rmrep_globals_frame : forall st m a bs rid,
  rregions_wf st -> wr_in st rid a (Z.of_nat (length bs)) -> rmrep_globals m ->
  rmrep_globals (write_to_mem m (wa a) bs).
Proof.
  intros st m a bs rid WF WI (H1 & H2 & H3 & H4 & H5).
  destruct (rwr_in_image st rid a _ WF WI) as (D & A0 & A1).
  unfold rmrep_globals. unfold RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *. split; [|split; [|split; [|split]]].
  - apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H2|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H3|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H4|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H5|lia|lia|cbn; lia].
Qed.

(* [comment removed for export] *)
Lemma rarea_rep_frame : forall st m a bs ar0 ar,
  rregions_wf st -> (s_areas st) !! ar0 = Some ar ->
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (conc st ar0 + 4096 <= a \/ a + Z.of_nat (length bs) <= conc st ar0) ->
  rarea_rep st m ar0 ar -> rarea_rep st (write_to_mem m (wa a) bs) ar0 ar.
Proof.
  intros st m a bs ar0 ar WF Har A0 A1 D (H1 & H2 & H3).
  unfold rarea_rep. split; [|split].
  - apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
  - intros k Hk. apply rw_cells_frame; [apply H2; exact Hk|lia|lia|]. unfold AREA_HDR, META_SIZE, NSLOTS in *. cbn. lia.
  - apply rw_cells_frame; [exact H3|lia|lia|cbn; lia].
Qed.

Lemma rgroup_rep_frame : forall st m a bs b gh,
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (conc st b + 9 <= a \/ a + Z.of_nat (length bs) <= conc st b) ->
  rgroup_rep st m b gh -> rgroup_rep st (write_to_mem m (wa a) bs) b gh.
Proof.
  intros st m a bs b gh A0 A1 D (w8 & H1 & H2). exists w8. split; [|exact H2].
  apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
Qed.

Lemma rshadow_rep_frame : forall st m a bs rid r,
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (r_base r + round_up_pg (r_len r) <= a \/ a + Z.of_nat (length bs) <= r_base r) ->
  rshadow_rep st m rid r -> rshadow_rep st (write_to_mem m (wa a) bs) rid r.
Proof.
  intros st m a bs rid r A0 A1 D [HW HB]. split; [apply wr_at_write; exact HW|].
  intros o v Ho Hc. destruct (HB o v Ho Hc) as [Hb Hv]. split; [|exact Hv].
  apply bytes_at_write_other; [exact Hb|lia|lia|cbn; lia].
Qed.

(* [comment removed for export] *)
Lemma rarea_conc : forall st a ar, rregions_wf st -> (s_areas st) !! a = Some ar ->
  exists r, (s_regions st) !! (fst a) = Some r /\ conc st a = r_base r + snd a
            /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0 /\ r_kind r <> RKGroup
            /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP.
Proof.
  intros st a ar (_ & WR & _ & WA & _) Ha. destruct (WA a ar Ha) as (r & Hr & A0 & A1 & AL & NK & _).
  destruct (WR _ r Hr) as (B0 & BAL & _ & BC & _).
  exists r. rewrite (conc_region' st a r Hr). repeat split; auto.
Qed.

Lemma rgroup_conc : forall st b gh, rregions_wf st -> (s_groups st) !! b = Some gh ->
  exists r, (s_regions st) !! (fst b) = Some r /\ conc st b = r_base r + snd b
            /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0
            /\ 0 < r_base r /\ r_base r + round_up_pg (r_len r) <= ATOP.
Proof.
  intros st b gh (_ & WR & _ & _ & WG) Hb. destruct (WG b gh Hb) as (r & Hr & K & B0 & B1 & AL).
  destruct (WR _ r Hr) as (R0 & _ & _ & RC & _).
  exists r. rewrite (conc_region' st b r Hr). repeat split; auto.
Qed.

(* [comment removed for export] *)
Lemma rmrep_wr8 : forall st m p v r,
  rmrep st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p < round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> ~ (snd b <= snd p < snd b + 9)) ->
  0 <= v < 256 ->
  rmrep (wr8 p v st) (write_to_mem m (wa (r_base r + snd p)) [b8 v]).
Proof.
  intros st m p v r MR TK Hr Hk Ho Hgrp Hv.
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof (lr_lo_group r Hk) as LRr.
  assert (WI : wr_in st (fst p) (r_base r + snd p) (Z.of_nat (length [b8 v]))).
  { exists r. cbn. repeat split; auto; lia. }
  destruct (rwr_in_image st _ _ _ WF WI) as (D & A0 & A1). cbn [length Z.of_nat Pos.of_succ_nat Pos.to_nat] in D, A1.
  assert (Hconc : forall q, conc (wr8 p v st) q = conc st q) by (intros; reflexivity).
  split; [|split; [|split; [|split; [|split]]]].
  - (* [comment removed for export] *) exact WF.
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|]. eapply rmrep_ctx_frame; eauto.
  - eapply rmrep_globals_frame; eauto.
  - intros a ar Ha. cbn in Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & _).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra) as LRa.
    apply rarea_rep_frame; [exact WF|exact Ha|lia|cbn; lia| |exact (AR a ar Ha)]. rewrite Ca. cbn.
    destruct (N.eq_dec (fst a) (fst p)) as [E|NE].
    + rewrite E in Hra. rewrite Hr in Hra. inversion Hra; subst ra. congruence.
    + destruct (rwr_in_other st _ _ _ _ ra WF WI Hra NE); cbn in *; lia.
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _). pose proof (lr_lo_group rb Kb) as LRb.
    apply rgroup_rep_frame; [lia|cbn; lia| |exact (GR b gh Hb)]. rewrite Cb. cbn.
    destruct (N.eq_dec (fst b) (fst p)) as [E|NE].
    + rewrite E in Hrb. rewrite Hr in Hrb. inversion Hrb; subst rb. specialize (Hgrp b gh Hb E). lia.
    + destruct (rwr_in_other st _ _ _ _ rb WF WI Hrb NE); cbn in *; lia.
  - intros rid r' Hr' Hk'. cbn in Hr'.
    destruct (N.eq_dec rid (fst p)) as [E|NE].
    + subst rid. rewrite Hr in Hr'. inversion Hr'; subst r'.
      destruct (SH (fst p) r Hr Hk) as [HW HB]. split; [apply wr_at_write; exact HW|].
      intros o v' Ho' Hc.
      destruct (Z.eq_dec o (snd p)) as [->|NEo].
      * rewrite cell_read_wr8_same in Hc by assumption. inversion Hc; subst v'. split; [|lia].
        apply bytes_at_write_same; cbn; lia.
      * rewrite cell_read_wr8_other in Hc by exact NEo. destruct (HB o v' Ho' Hc) as [Hb Hv']. split; [|exact Hv'].
        apply bytes_at_write_other; [exact Hb|lia|cbn; lia|cbn; lia].
    + eapply rshadow_rep_ext; [apply get_shadow_wr8_other; exact NE|].
      pose proof (lr_lo_group r' Hk') as LR'.
      apply rshadow_rep_frame; [lia|cbn; lia| |exact (SH rid r' Hr' Hk')].
      destruct (rwr_in_other st _ _ _ _ r' WF WI Hr' NE); cbn in *; lia.
Qed.


Lemma rmrep_wr16 : forall st m p v r,
  rmrep st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p -> snd p + 2 <= round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> snd p + 2 <= snd b \/ snd b + 9 <= snd p) ->
  0 <= v < 65536 ->
  rmrep (wr16 p v st) (write_to_mem m (wa (r_base r + snd p)) (le2 (wz v))).
Proof.
  intros st m p v r MR TK Hr Hk Ho Ho2 Hg Hv.
  rewrite le2_split by lia.
  change (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256); b8 (v / 256)])
    with (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) (wa (r_base r + snd p) + 1) [b8 (v / 256)]).
  rewrite wa_succ. unfold wr16. rewrite (wr8_mod st p v).
  replace (r_base r + snd p + 1) with (r_base r + snd (aadd p 1)) by (unfold aadd; cbn; lia).
  replace (Z.shiftr v 8) with (v / 256) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (Z.mod_pos_bound v 256 ltac:(lia)).
  assert (Hd : 0 <= v / 256 < 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  apply (rmrep_wr8 (wr8 p (v mod 256) st) _ (aadd p 1) (v / 256) r).
  - apply rmrep_wr8; auto; [lia|]. intros b gh Hb E. specialize (Hg b gh Hb E). lia.
  - apply ticks_ok_wr8. exact TK.
  - cbn. exact Hr.
  - exact Hk.
  - cbn. lia.
  - intros b gh Hb E. cbn in Hb, E |- *. specialize (Hg b gh Hb E). lia.
  - exact Hd.
Qed.



(* [comment removed for export] *)
Lemma rmrep_meta_store4 : forall st m g (f : meta -> meta) (off : nat) v,
  rmrep st m -> meta_slot st g -> 0 <= v < 2^32 ->
  (forall mr, cell_at (meta_cells st mr) off = Some (C4 (wz (match off with 24%nat => m_avail mr | _ => m_freed mr end)))) ->
  (forall mr, cell_upd (meta_cells st mr) off (C4 (wz v)) = meta_cells st (f mr)) ->
  (off = 24%nat \/ off = 28%nat) ->
  rmrep (upd_meta g f st) (write_to_mem m (wa (conc st g + Z.of_nat off)) (le4 (wz v))).
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#3J%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000g001VS10g0029S11g002WS12Q!s%1g003<S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003aS1;Q10Q11Q15!s\%<O1pB1!tB%4CS1=g005eS1>Q1>!s?+7IS1?g007hS1@g008FS1Af5f4O2g00:;f6!s1&;gS1BQ1=!s%$Bg00<AS1CQ1CQ1BQ1@Q!sd$=eS1Dg00>@S1EQ1;Q1CO1g00>ZS1F!s`$Cg00>nS1GQ!t^$?Bg00?`S1Hg00@>S1I!so%@WS1JO4S1Kg00A0Q1HQ1Ig00AQS1L!t=$Jg00AoO6S1MQ1CO4S1Ng00BMS1O!t7$KQ!s?+Pf2g00BfS1Qf:O1O6g00DKS1RQ1Cf1O2S1SO3Q1DQ!u2$DmS1Tg00EIS1Uf0O2S1Vg00EgS1Wf0g00FCS1XO2O2S1YQ1EQ1=f8g00GgS1Z!t8$IIS1[g00IfS1\g00KLS1]g00KiS1^f0!sa%_O2S1`O3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2!tp$TQ1Uf3O2S1aQ1Wf3g00MPS1bg00MmS1c!yU$!yM&dQ1cQ!yD%eO2S1fO2O2Q1>!u'$;g00NKS1g!wg$OmS1hg00QPS1if:f0O2f6O2Q1RQ1gg00S=S1jg00T_S1kQ1?Q1@f6g00VDS1lf0O1!s:&0Q1lf1!s512!s513!s514!s515!s516!s517!s518!s519!s51:!s51;!s51<!s51=!s51>!s51?!s51@!s51A!s51B!s51C!s51D!s51E!s51F!s51G!s5,g00WiS1mfHO1Q1lfIO1i233n22i243n23n0112300020010124i253n21!s>$5!s>,3i263n20!s>$6!s>,5i273n19!s>$7!s>,6i283n18!s>$8!s>,7i293n17!s>$9!s>,8i2:3n16!s>$:!s>,9i2;3n15!s>$;!s>,:i2<3n14!s>$<!s>,;i2=3n1!uN%=!s>&112<i2>3n12!s>$>!s>,=i2?3n1!uf%?!s>,>i2@3n1!uf%@!s>,?i2A2n!ue%A!s=,@i2B2n!ud%B!s=,Ai2C2n!uc%C!s=,Bi2D2n!ub%D!s=,Ci2E2n!ua%E!s=,Di2F2n!u`%F!s=,Ei2G2n!u_%G!s=,Fi2H2n!u^%H!s=,Gi2I2n!u]%I!s=,Hi2J2n!u\%J!s=,Ii2K1n!s<$K!s<,JS1ni2L3off!sA$L!sA,KO1O1O2O3i2M2mrpB112M!#3;$g00YNS1oQ!#3;%YnS1pQ1if;f0O2f7Q1jQ1kf6!sh$3!s?%8f0!su%!so%g00[RS1qQ1EQ1?f7g00[lS1rQ!s%gg00\KS1s!#5T$tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20!u4$!s$4S2!uI$!u+%!tF02!sJ-2O3O2Q1Ag00\jS23f:f9f<O3g00^PS24f;g00_TS25Q1[g00a0S26f<f:O2g00bRS27f8!vN$1g00c2S28Q1kf7!vp%O2!#=M$!s+5f0!#=,$Q!#=$0Q1DQ!#<v+Q!#<q&Q1NQ1Pf2Q1Qf<O1O6Q!#;G'!#:o&:Q!#::&!#:5&!#:/&!t4S3Q1Qf=!t49;Q1Zf3Q1_O2!t;7!#;7+7O2S29Q1Wf7Q!#:e1!zK$Q1hQ1if>!zF$:!#:V&!zN%!#6?%:Q!#:G&n!{Y<!{S/Q!{N&Q!{I%?!t%$;!{I&:O!{I+?f<!{I1Q!{D+;Q!yK-;Q!y4+Q23f>f=f@O3Q24f?Q!x}$Q26f@f>O2Q27!w]$2O1Q!xn%;!xnG!wWK5Q1Qf?!wW9=Q1Zf5!wW6!t&J6Q1Qf@!t&%RQ1Cf2O2!t12>Q1Zf6!t14!xZ,;O2Q1Wf;!xW?B!wT$>!xW8>!xWaC!t%$?!xW&>!xW,Cf@!xW;?!xW/?!xW1BfAfD!xW%C!xW,DfB!xW%@!xW0?!xWG!wJB8Q1QfB!wJ-4!wJ4@Q1Zf8!wJ-!sxA9Q1QfC!sx-5!sx+!w{'1O2S2:Q1Wf1Q!#GC$!t9&AQ1Zf9Q1[Q1\Q1]Q1^!sR%;O2S2<!tN%!sm,?!xj%?!xj?F!wg$B!xj8B!xjaG!t%$C!xj&B!xj,GfD!xj;C!xj/C!xj1FfEfH!xj%G!xj,HfF!xj%D!xj0C!xjG!wj<;Q1QfE!wj-7!wj44!v{%4!wg1DQ1Zf<!wg04O2!s$$!wa'!sg'5O2S2=Q1Wf5!sj1EQ1Zf=!sj0!sR$>O2S2?!tW+!sk$C!tT%C!xQ?J!wN$F!xQ8F!xQaK!t%$G!xQ&F!xQ,KfH!xQ;G!xQ/G!xQ1JfIfL!xQ%K!xQ,LfJ!xQ%H!xQ0G!xQGDQ!#;0'!w&/HQ1Zf@!w&08!wn'!v|,!vR$WfF!v|?M!uy$I!v|8I!v|aN!t%$J!v|&I!v|,N!w?$!v|8J!v|/J!v|&fIQ1AfOfN!zA$g00dOS2@fPO1!s5%fJS2AfPfO!sF'hCS2BfO!sF'j@S2C!sF/l;S2D!s7%g00n7S2E!s4%!s$'!x>&OfNfQ!x>%P!x>,Q!so$27fM!x>0L!x>'f0Q2@fR!tL$Q2AfSfR!|J%2B!s<+C!s<-D!s2&2E!s/%!tS,!se$TfS!se+S!se+!s<,D!s2&2E!s/%!u80SfRfU!u8%T!u8,U!sW%7fQ!u80P!u8/AfVfU!tG+V!tG+WfV!tG+!s2%2E!s/%!u+-BfW!sW+XfW!sW+!s2%2E!s/%!tv-WfVfY!tv%X!tv,Y!sU%7fU!tv0T!tv/BfY!t9+[fZ!t9+!s2%2E!s/%!th+Cf\f[!sK+!s2%2E!s/%!t\+[fZf]!t\%\!t\,]!sS%7fY!t\0X!t\/Cf^f]!t,+_f^!t,%!s/$!s=+`f_!s=%!s/%!tB%_f^fa!tB%`!tB,a!sQ%7f]!tB0\!tB/Dfbfa!sw%cfbO2g0103S2FfdfZfVfAfNO5Q1Bg011mS2GQ2GQ!#=x'2G!#94%H!s=$G!#_B$Q1LQ2GO4S2HQ1O!s:3Ig013SS2J!s?$@f[O3S2Kg0140S2Lfe!#9n&2Gf0O2S2M!#4B%EQ1@Q26fe!wG%[g015WS2Nf0O1g017;S2O!sy/P!#4|/Q2P!v_%1T!v:$PQ!#]v%!s%28!v9$!s$+S2QO2S2Rg017XS2Sg019AS2Tf0!sD%!{I&!tk$g01:dS2VQ2PQ!s]%WQ1U!tR$g01;DS2XQ1Eg01;]S2Yg01=BS2Z!u5&>fS2!u,$\!zM%1W!u'$!uT$O2S2]!uz-V!s>&!t4$!t1&!uL%!s=&UO2S2^g01@KS2_p,2rc!sl%`!{1%S2a!|~'O2i2N1!#aY$NO2Q1BQ!xR@2HQ2IQ!x'+\O3S2bQ2Lff!w~$!wt4ff\!wt$!tj+O!s`/c!wj2c!wj0c!uW%!w'0!ut$!s?%S2d!us%!uD/!u?%!{{&dfcff!{{%e!{{,ffd!{{%b!{{0a!{{/!uvK^O3S2eQ2Lfh!uv9h!}z$!uv6!s`$f!uv2f!uv0f!uv;!s?%S2g!uv5!u-J_O3S2hQ2Lfi!|~-!y:$i!u82i!#3l$!u8$1!u8/!sj$j!u82j!u80j!u8&SQ2Tf!|_&k!uD3!sK%S2l!|<'Q!|7$Q2YQ2Z!tA%!|$$m!|$21!{:%n!st1!ts&!|$5!s=$kO2Q!{x0o!{x'p!v`,!yR$hfgfj!yR%i!yR,jfh!yR%f!yR0e!yR-!wDFaO3Q2Lfk!wA-3O2S2q!wA2lfb!wA+4!wA/bO3S2r!wA2r!wA0r!wA/4!wA%s!wA3r!vG/!w>14!w>+t!w>24!vX%u!w>34!w>9!s=$sO2S2v!wA1w!wA'x!z{3!us$mfc!us+5!us/cO3S2y!us2y!us0y!us/!#tq$2z!us3y!us=5!us+{!us25!u2%|!us35!us/S2}!uv,!s@$zO2S2~!uv030!uv&31!z70lfkfn!z7%m!z7,nfl!z7%j!z70i!z72!vX$ofe!vX+7!vX/eO3S32!vX2!sC'fO3S3!#SH,[Q33!}P%34!vh&8!vh$35!vh2!sN&!vh88!vh'36!vh28!u|%7!vh38!y]98O1Q!tH$!vb0!#K}%S39!yX-!uN1gO3S3:!uN0:!y5/9!uK%;!uK3:!uK=9!uK+<!uK29!te%=!uK39!uK99O1Q!tH$!uK0>!uK'?!y,-pfofr!y,%q!y,,rfp!y,%n!y,0m!y,/!v,1iO3S3@!|<0!sA'jO3S3A!v:/<!v:%B!v:3!sK%S3C!v=8<!v=&!v:2<!uT%D!v:3<!v:9<O1Q!tH$!v:0E!v:'F!x]/!u;-kO3S3G!u;/=!u;%H!u;3!sK%S3I!u;8=!u;9=!tU%J!u;3=!u;9=O1Q!tH$!u;0K!u;'L!xM+tfsfv!xM%u!xM,vft!xM%r!xM0q!xM2!uu-mO3S3M!uu/?!uu%N!uu2!sX+nO!}u>@!u|9@!u>%O!u|3@!u|9!s=$!t[$@!t[%P!v03Q!v0'R!tu;oO3S3S!tx=A!tx+S3T!t{0A!t1%U!t{3A!t{9A!t{+A!t{%V!t{3!#Q2%S3X!x'&xfwfz!x'%y!x',zfx!x'%v!x'0u!#7Y4!u]-qO3S3Y!zX&Z!u`8D!wZ9D!tk%[!u]3D!u]9D!u]+D!t_$!uZ2\!uZ']!tM3E!w/-^!tP0E!sm$!tM2E!tM9E!tM+E!tM5!tH%_!v|&|f{f~!v|%}!v|,~f|!v|%z!v|0y!v|-!u+/G!u+&S3`O1S3a!u/0H!u/7H!u/9H!u/+H!u/%S3b!u25c!t-0I!t-7I!t-9I!t-+I!t-'d!t-1!v5%p+01Ap+01@p+01C!v>$p+01B!vA+!s>$!sM$!vG%~!vG0}!zE/!tw'K!tw7L!tw9L!tw+L!|6%e!x33!so3M!so9M!so+M!xy5!uc,Ep+01Dp+01G!uc+F!uc0G!sM$!uc$!v2%!uf-!v9$!}08NfO!tf9P!tf+P!wP'f!ti/g01An!s4&!ua$T!#VR9!s%Tg01CYS3gQ!s%812Q!sA;!sS6!$6~$3hO1S3!#D\$1S3j!s/%!s$,S3k!s93!s$U!#3H0lQ1T!s8,!v9k!ue@!u:fS3mO2!xJ$D>S3np+01K!|R$f|fRfgftfNO7Q1Tg01F9S3o!#ei$!yF$RO!#H9+!},%3S3p!st&GaS3qQ1=Q1Z!}\%!#kC-y!#3;$rO2S3s!sK$!z\%!{<$Mf0O2!{K,M!{A%2S3t!sj0z!#4%&uO3i2O1gpB012OQ3qQ1@!se,L!{o%2Q!t<%v!sC$EQ1@f0Q!sa%P1z!sa$Pg01H?S3wQ1@Q3vO2!sh'Q3s!uI$HY!sw,Q3r!t8$!#RW&RQ2GfSO2S3x!s;'g01JE!#`d%i2Q1o!t4$Qg01JZS3y!#\e&E!sk2TO2S3zQ2MO3i2R1x!s\$RfSQ3w!sP+3xO2O4!#Su:!uh%3Q2!ty$LO1O6fOO6O4O!uF$JfpO6!w80!sN$JO2Q3vO3Q!ti,D!tl0!t;=D!t;+NO1O6S3{!#[^+TQ3o!#o{$!wX'N!td%!#4d&J!|L%|O!#Kw-|Q27g01K4S3}Q1<!#5%+!#8r%O1S3~O2Q2^O2!sZ$UQ3~!y#%!#^Q&fT!wg$?Q1v!s+$!uC03{!w4&UO2S40!tz/UO1Q!t\6!#bv$!{`&U!#6$'U!t^%S41!tW+!sR'!t[-Kg01KTS42!voJCO3S4!vr'MO1O6Q3zO3S44!tv,T!vr/!|3$KO2S45!vu&I!te%6!u?/46Q27Q1vO1S47!uC+T!uC+T!uC'8!uC+47O2S49!|x$4:fP!|m,!}E&c!#4X/!#6|%4;O1S4!#Mc$4=!}g$!sN2!$GO'4>O1S4?O1S4!#GR$4A!~9'Q!$'4%!w]+1[f0!yL04B!uU0B!t}$Q!wR$!u&%!~7%!~r-!ue&O!w22C!t<8!t?%1[Q!u:%4Af{!v#%D!z|24E!tV0E!tV;!#w^&!wg$!#wa,!s6&2!zF3!tQ$!z2/O!}'0S4FO2Q!t\5G!t\0G!t\4fm!tE,!#y8%!#7R-E!ui0|!ui%HO2S4I!#7R2P!#7R0Pp+01F!s8%!sg+}!{q&!uR-X!uR2X!uR2GO3!sk2!~;&!u^&M!u^%J!u^0JQ!{;-X!{;+!#sv$2!us+i2S2HGpB112S!#9%$S4K!uK0OQ4I!uL/Op!#BE%4HO2O3S4L!#3`%2!$J?$!#~e4p+01Rf0O2S4Mf!~x$!#~k31!#~kCS4N!#~n>p+01Sf0O2f2!t#%p!#6~%!#~t$!sE$!wi'1!#~z-!wK'Z!wK2Z!wK2IO3S4O!wN1p!#H+$!wQ&f2!tv%!#sp/4P!wN/Z!wN+Z!~<%Q!wQ0T4Hupd!th$Ti2U3Hat!s3$U!w`$LS4R!v};Q!v}%SQ2!v~4m!#t[$O1S4TO2S4U!ve=4M!x3$!v]'M!s\%V!v`+R!xn$!#tB%4W!so,@!s%/g01KoS4Xg01LOS4Yg01M;S4Zg01MgS4[!sI%NPS4\!sW$uO2S4]Q!s?'O9S4^!s1&bS4_Q1@Q4AO2S4`Q!sX&rQ1s!tR%aO3!s;'sO2S4bO3S4cO3g01PKS4dO2Q4XQ4YQ4Z!t/%!sT'vO2S4e!s:'^!s+$!t-+tO2S4fO3S4gQ!sy%hO3Q4dO2g01Q7S4iQ4YO1O3O3S4jQ1o!s5$g01QWS4k!sr$k!u8%R5S4lQ1@f4O2S4mf2g01RSS4nQ1@O1O4S4of1!sT%Q!sO%5O2S4pf3Q!sJ-qO4S4rg01S1S4s!s=$g01SOS4tg01T3S4u!s;'T^S4vg01U=S4wQ4wg01U]S4xg01V=S4yQ!sQ&Q4vQ!sG$Q!sB%aS4z!u%%WLS4{!u}$3O2S4|g01WoS4}g01XVS4~!ty$!sG%!#:U%2S50!s9&!#;;&2S51O3S52O4g01Y9S53O7S5!s3$YS55Q4wO1Q4t!t]7Q!tt9Q!to$Q!tO%51g01Z;S56Q1@!#X}$57O3S58Q4}!tZ&4>O2S59O4Q!tK%:Q!tFAg01Z^S5;!tbU!tT%1UO2S5<!tO,14O2S5=!tO&!siB=g01[BS5>!st'cQ!#OS'!#>z$!}D$5?O2S5@!sz&O7S5A!uM+!u1W4|!t~$~!vy-2!s/'!tV$4=O2S5Bg01[iS5C!s?-AO2S5DQ5=!{n$5EO3S5FQ5BO3S5G!uk'!tbX!tM%G!v$,14O1S5HO2S5IO3!u$,50Q59O3S5J!w'I!wc$5I!y%+KO7O7O8O8O8g01\L!sb,xO2S5Lg01\nf0f2Q3wg01]`S5Mg01^@S5NO2Q1EQ!s6%`f0f2O2Q5NO3dg01_!$g?$Uf1O3O4S5Oi2V4__ffpB212Vi2W8__varmap!s8$Wi2X5__wit!s5$Xi2Y4__x1pB012Yi2Z4__x!#Am$Zi2[4__x3!s4$[i2\4__x4!s4$\i2]4__x5!s4$]Q!#7>0Q1Tf0Q1[f1f2O2S5PO2S5Q!#:F$f!#rJ%5Rf5O2S5SQ1DQ!$B?&5?O!sW$!#e-$Tf3!#;o'f4!sU%U!#@+/6O2S5VO2S5WO2S5X!yZ&Y!#;^-5YQ5HO2!sj%7O2S5ZO!#H4&!xW%[!#DX$!$@+512Y!s+$Z!s+$[!s+$\!s+$]f0Q4Qp+01AQ4O!#<`&!#=t$f7fJfxO8S5\i2^7__arith!w6$^!#>E+Y!#>E1Y!#>E1H!#Bj2p+01@!#>B$S5]Q27Q2!}^$^O2S5_!ui0_!#>I-Y!#>I'Y!#@o%5`!#>I'e!x/$T!s+$Up+01Lf1frfqO8!s9$Sp+01Mfsf2O7i2_1H!s<$_!#Aw$!#FI,2!#FI'4IQ4KQ!#C1+2Q!#?264SQ22!#>~2l!#>~'5aO2S5b!#>~@2Q4VO3Q!#>\;Q!#;w+Q4rQ!#:m%!#8Y:54!#7[AQ!#7}CQ!#5xm5F!#4B,!#N|$hO1S5c!v>%dO2S5eO3S5f!#5VefQ!#5C&!#55+!#4`-Q5LQ5O!#3X$!#3L$!#3C$!#3;$!#33$!#3'$!~{%!~s95QQ5SQ!~:15XQ!uB%g!z~0g!}i%!}`$!}UYQ5\!}#:!|I&2O1S5hO2S5i!tI0i!|I%!|1Y!|+,n2001000010211000!s'$Q3tfLO6Q45f0O6O4Q1DQ44Q4:O2eQ!#Yh1H!xX%jO2S5kg01_kS5l!sB/O6O4g01aOS5m!tR$Q43!#Vi%5kO1O4Q1=Q!#_<$!#Mf%f0O2S5nO2i2`1q!t{$`!#Ph-!#iw%Mp!#]2&OO3S5of0O2Q5n!|u&`Q42Q2@Q5oO!$Ef$AQ5o!#jE%N!#jE/O!ss$!#PK'K!#4&$p!#jH-J!u[%qO3S5rO2S5s!sy$BQ5rO1S5t!s4$CQ5oQ!sE%u!s7$D!s7,vQ2E!s4,wO2S5xO2S5yO2S5zO2fkQ42Q5sQ5zg01c7!sR$oQ5r!#<V$e4g01fX!uC$O2f0g01h9Q5o!uC%5pQ5q!#[g/EO3S5{fkf1fgO8O6!t'$tQ5yg01j8!uk+!sa'!sQ&cO8!sO$uQ5x!$Wg&!$W{;1Q1Q!wO&!sr%p+01QO3S5|!$X8,!x8$}O3g01l;S5~!st$!x8%:g01m]S60!sl&R!sg$p+01TO3S61!x=$60!s7$f0O2O3!$jh$3wQ1:!s?&U!t5$=f!$2Y%!yA%f0O1!sL0SQ55Q1=!#U=$n10112Q00021012200i2a2q0!sb$aQ5~!tk%Q!tf+!ta$P!sn$O3S62!tf-S!tf%!z-&1>Q3q!tD,Tg01oBS63!#P,%64Q1:!#8n-4XQ1gg020fS65!u'$!s8$Q65!tK,S!v8+UO3S66g022HS67!$=C$!sY2!sE$3lS68!sE2!#RW'!#G[%!s=1l!s=265Q1kg025OS69!sB,i!u+$O3O3O3S6:O3S6;O3O3!tQ/!wZ%63!tN'S6<!sE6!u4+S6=!sE6!u4,6:!t='>O3i2b1b!wl$b!w-1Q6!#e$%S6?!w%7Q!tS-!w,$!u-&6>O3!sv9!$uo%S6@!svB=!t#2!t~&!t%0w!sd35Q64!s40?!s40@!s4+4T!s/&5a!wa/Q69!#?h&!w\1!s$&2!xz$1!u=+f!s1+1O6!sB'7!sB,7!sB33!sB,3!sB+!#@g-iQ!}U&!#XT$!}U&S6A!#9z$MQ1>Q6A!#@|%2F!sJ%4f3fpf2O5!$M&R5!#mU'U!$J27!s@$f5!#Dw'!$J5/5O3S6B!$=906!#g=/6B!#I`$6C!$J84!sB&Q!}4%D!$M05O!$OIS6!uE+V!uE+S6E!uH3V!%1Z$!uH56O3S6F!w7%G!uK-FO2S6H!uN-F!u2%!uK5F!uK/I!uK6g027;S6J!#43%T!#48'V!$#P'U!#<1/V!sM$O2S6K!#<4%R!|O%L!#<4-QO1O1S6MO3f6f5O4!$P#N8O3S6N!vW&X!xv<Xf8!vT9!sf$O!xv2O!xv0O!vN;O!$%D,!$P&U9O3S6P!u1&YO1O6S6QQ!$O~2!sC$f9!u4+!$P%/!si$R!u42R!u40R!u4&!$Ou2!s?'!u4%!$NT+!xL+Xp+01Wp+01Z!xL+Y!xL0Z!w:%2S6S!xL&V!xL%T!xL/!#uA$3f:f9!xI$!v8F;O3S6U!v8&[!xC%q!v55\f<!v5+!$Nu/<O3S6V!v52V!v50V!v5&!$Ni2!s?'!v5%!$MH7p+01]f=O2S6W!tL&!$MN/=O3S6X!tL2X!tL0X!tL&!$MB2!s?'!tL$!$Kv'!wY+\!v-$p+01^!wY+]!wY0^!sM$!#F2'ZO!$1Q1!#SI$3f>f=!wS+!uJ'_!$wq$!uG$!$L=/?O3S6Y!$L=9@O3S6Z!uT0Z!u;%!$L-3!s?'!uT%!$Jh<AO3S6[!sy0[!sy&!$J\2!s?'!sy%?!vM1`!uL$p+01b!vM+a!vM0b!sM$!vM+^!vM3]!vM&BfA!vM%!tw1CO3S6\O2S6]!tz,!sD+DO3S6^!u/&!$IQ2!s?'!u/%!$H3:EO3S6_!si&!$H#2!s?'!si%L!up/dp+01cp+01f!up+e!up0f!sM$!up+b!up3!$`4%fFfE!up+!tg-GO3S6`!tg&!$Fq;HO!$Fq-!$EJ<IO3S6a!sQ/X!uB,hp+01gp+01j!uB+i!uB0j!sM$!uB+f!uB3!$[|%fJfI!{[/!tO-K!tw1!x<$3^Q3_!tU,lp+0!su%n!tU+m!tU0n!sM$O2S6b!tX&j!#5e$c!t[/i!#;3$dO3fNfM!t^$3aQ3cQ3np+021fQfPfIp+01NfOfEO7Q!#UU$IO!$5V&I!}R/QO3O2O2g0294!uO$=fR!v,%3S6eg029HQ1=!#Mr&=O1Q1K!sH'6!s^%`S6fQ6eQ2XQ6eO1O2Q6f!sq&S!u$%3S6g!sE$gO1!v0+22!t~$p+024!v0'23!v0/!s9%!#|m'20!w_3o!w_&TfS!w_+=fT!vY%3S6h!#_{$!w@$!u9'!#Q+80Q1Qp+026!#Pr,U!#4`$!#9eD1O3S6i!#9e$27!$ac,O!sh+!#5z%28f!}_$!wN$P!wN/2O3S6!$e{%!#3'03O3S6kO2S6l!|T34O3S6m!z8$S6n!#cl%R!y7%oO2Q6DQ!$1'0!$,]$6F!#5>/2;p+02:p+02=!wO+<!wO0=!sM$!wO+9!wO22!$\_$6pO3f7f\O4i2c4LRa'pB112ci2d4SaL!s4%di2e4Sa1!s4%ei2f4Sa0!s4%fi2g3C!s]&gi2h4Hr!s4&hi2i3H!s3&ii2j2a'pB012j!xD=!xf&!xG$5!xG-T!xGJ!}F%3S6q!xJ&6!xJ-N!xJ4!}i$m!xM+OO!#iG0mO3S6r!xP6!~Z$O3S6sO2!xP2!{K%3S6t!xS&u!xS&!#Fq%vO2!#4<4!|9%3S6w!#4B,!xv%S!xv+S!tl12!{&$x!~i&:@S6y!vs=22!vs&!%D7%!sN'!wN+f0!w0&\O2S6z!#Qj%Qf!wG&!ug%2S6{p+01f!#Ok%!sl&6{!sb&[!wl-!t-%!sb'oO2S6|!t>/!sC&f^O2S6}O3!{B,>!z}+@!{B+?!{B0!uu$>O2S6~!{E&!$^?$70!{H/!%B,%!xt$f_O4!%6]66|Q6z!u&9!%AF$!tr$]O2S71O3g02:\S72!sR,C!s1,;!%GV$f0f0!w7$!#\L6k1!#Ru$k!t4,1O2Q6}f0!vq&!s:%f^!tb&!s5$2f_!#^0$!s7'3f`!#n|%CfaQ1C!vZ,A!v=+!$Qm'2!$Qm/2!sg$A!~v+?!vW%3!vW/>!zh$74!vZ%9fbO!#vA$2Q6y!tP&4!#aH2!uE'5O2Q5!x=0B!tf+D!ta+C!ta0D!sM$!ta+@!#4Y2?!x7,:f1!x7$12ii2l3ar!#3X$l!tZ84O2S75Q75O!#Qr'29!ts$!~;&Q1Dg02;9S76g02<\S7!tO$B!vI/9O2S78!#^N1>C!$NL&!vH$9!#]Q12Cg02?hS7:p!#4v%!#_g1g02ALS7;!sE'!#_o3UO!#Zq/S7<!#Zp%!$Bu$@Q1YQ76Q!t~%DQ!#w9%!u+$Ep!#8G%!#J3$!s0$i!s?$g02C2S7!|i$E!$<p$2;Q2<!#L`%4!#nd,0!t+,BQ1[Q78!$Pt5!$RJ0S7>!$2p$1gg02D\!%SD02!sM,?g02F>Q7!z9$!uZ/@O4!#G;&!tL+C!y:/:O2S7A!vH&!w<5DQ!w7%6!w75Q!w2%!%WZ$1Q!vm@E!vm0Fp+02<O2S7B!vp4FQ!vk%F!vk&<!vkDC!vk$AQ!vJ$!ug%!|8,!z-$!|=$E!|8+D!|80!xJ$CO2S7C!|;&A!|;3@!|;,!ui$7O4f!tO-EQ7B!v_<F!v_&8!v_<8!v_GH!v_0Ip!}y$2S7D!v_4I!v_&I!v_&?!v_DF!t#,Gp+02=O2!vk0!t\5I!t\0Jp!vB$2S7E!t\4J!t\&J!t\&@!t\DG!t#,Hp!#:2$!t\,!xG,!tx$!y_$I!xG+H!xG0!vC$GO2S7F!xG&E!xG3D!xG,?p!~A$4f0!uc3K!uc0Lp!#6W$S7G!uc4L!uc&L!uc&B!ucDJ!t#,Kp!#9;$S7H!uf-!$Lj$7G!tc$!}z&!ud&L!ud0M!sj$O2S7I!ud&!$PR$7J!ug/!#yE$7KO3S7Lf0!zt8!w#&!t^$!xI$MO3!{'&?!{'<?!{'-S7M!{-8!u-&!#xm/2O!t0%2S7N!u-&K!wl3J!wl%S7O!wP%f!#7-0!t~&!uw$!wd$OO3S7PQ7=Q7P!wP&E!wP$S7QO2S7RO2S7S!wY7Q7L!$PD$!{e-!$Q=/!#o+%2L!v/&>O1O2Q1:!wb,7L!wW/CO2S7T!w,5f0O1Q!vE;!u^'!v@/EO2S7U!un-!u73S7V!u:/Q7T!u;$S7W!u>$S7XO2S7Y!uD&bQ6yQ1?!$#T12G!y5%ZO2S7[Q1?Q5m!uA$!#J&-2CO3Q7J!$Xw&!#@U$KfnQ1vQ!$$%&!so%O6!sf&L!sf0BO3S7\!|`2J!#@9'H!zu%]Q47O4Q42!uL,!vg7!wV&M!z_2!vy%S7^O4Q7Yg02GfS7_!}'&!sp$7^Q7JQ7Kf6g02IOS7`p!|B%!#K]&!|R,p-!~r%!$2v1!$Hv7xO2S7a!s:1wO2S7b!$JO&2J4S7c!s1&]!s-%K>!$E]&7dQ4eO3S7!$Ib'!$K0%Q!sZ$Q7dQ4fO3S7fQ4c!uZ%g!#9,$Q!$J\$!$Ia&!$4c+!$IW+Q4mf2!$I-%6O2S7hO4S7if1Q4qO4S7j!$55B!$@<F0!$@<&7kQ!$G_^!$Ep-4;O2S7l!t$+m!t$`4|g02K\S7n!$4i&=!s/'BQ!$Da%DQ5!$MF$7o!}Y$!tF%p!uHc5>Q!$IX+7q!sua=Q!u8,9Q7l!tw+!$9XC;!xL\1!t1&g02LCS7r!sX7f8O6!tS/!xTF!$IF$|Q50O3S7s!$JM&8O8S7t!$95$!$97Zi2m4__x6!s4$mi2n4__p!$F$$nS7u!~;92:!~e%!|5%v!#V\$f2Q1[f5Q!$Dj-4O2O2S7w!#TT$W!%q$%!sV&7Q1[f8f9!#lb&29!%ki$TQ1UQ1[f6f7O!$:41S7x!$:C7!$:IC!s+$m!s+$nS7yf0Q1Wp+02=Q5?O2!#X3/EO3S7zQ2Np+01WO1Q7U!sP%!#<n'Q7Nf1fFfrfzp!$3H%25O=!$;R$i2o4cstr!s4$oS7{!$kp0T!#:[/Np+02!$mE'2!$ci$7!$kY+S7}Q1bQ!&0?%8O1S7~O2S80!$kB+2LgS81!$eT-2!$eT$S82!s902O3S83O2!sQ'@!#7k+Q4=O3S84!s>45dO3S85O2S86g02MNS87Q82Q83Q84Q85g02N6S88!$a-$!t=%O1Q27!sp%O!$az$?g02N[S89!t-+!#yW$!u[%!%`0&1f0O3g02O8!s1$2O3i2p1y!u^$p!s+$RS8:!uC&!tp+!$<j%!#CY,8;Q21Q4!$=,&4=O2S8<O<Q!tu?!t#58;Q22Q5d!sm&5dO2S8=O<!$sn$nO4Q86Q!#;]$J!#;]1!x5$g02O[S8>Q7zQ2QfF!#``+QO2S8?!s4'!#_y0FO3S8!$XQ%8AO2S8B!{E%g02PLS8C!xz$eO2S8!%,i&1!th$E!|F'eO2!s?'f!|K'S8F!s/'G!sN'!s\$Hg02Q4S8Ig02QPS8J!t,%f1O3pB0000i2q2H!&85$qS8KQ8HQ8I!si'fO2S8L!}5-qS8MQ!tr%!zf%NQ!tg+7~!tg+!z}%!t^%O!s/'P!t&&!tR%7~!tR,!tL'Q!tL080O2S8R!tL1SQ8>!}p&\O!%+6&!w-%!s;'O2Q!wC0!s>$^!sS&S8TO2S8U!#3_-g02R4S8!sQ']!s~'!%3W$1@Q2Q!$-L$8WO1S8!s<+!t#+1[Q1]Q2Qg02RUS8Y!tB2O2Q8TO!$<x$!t=%S2S8Z!sL2!%1M&!ts$[Q!#zn+!tf'_!u9+\!sT%8\!t,&!s~,YS8]!sU2Q1W!u7&2S8!%7h&2Q!s~,`!s~+_!vk%8_!sT$!s~-T@S8`!sU2Q8W!v#&!ug+aO!%0h,!sc,fS8a!sH3!sc+!tU+b!tU+b!s8,!sm-ULS8cg02UhS8d!sZ4eeQ8eQ8!|z1QO3S8!%YM%!w},!sG-RO3S8g!x-+Q8YQ8g!wz'2V!s3,!tV'Q8Z!s;'Q!wk3!s~-SO3S8h!ti&i!wt&i!wt0Q8]Q!sI&Q!w]3!sp-TO3S8!%Y%%8k!wf&k!wf0Q8`Q!sI&!wZ1!sm-!z|$l!wc3Q8aQ!s<'!wW0!s`-VO3S8!#sc%8nQ8m!sc,cQ8dQ!sB+oeQ8of4Q3wg02WQS8pg02X7S8q!{='!vR$eS8rO1S8s!v[<WO3S8!#oP%8u!v[&u!sh&S8vf;Q!si%w!|36j!y$+xO2S8y!sc$x!sc&f2Q8IQ8HfAf0f1!#<P%2S8zQ8HQ8RpB1!s5${fBQ3wQ8pQ!u2%1d!u2%EeS8|O1S8}Q8Of5!sr&F!sr1~!sr$L!sr&90fGQ!s[$91Q8Fp-0!#BN81!#Mu8g02XXS92!#Mf0~O2S93!s:1}O2S94!s:1|O2S95!s:1{O2S96!s:1zO2S97!#M}&!#Ng%Q4f!$pZ$98O!$CE,!#OW,!$q;$_!si$c!&Oa$2!sY&9!#Nr3!t8$2!$Bg$9:!sE393O3S9;!s=45O3S9<!s=&!tq+!u,&yO2S9=!sZ37aO3S9>!sQ'eQ4gO3S9?!u;/!#P;%O2S9!#Q~&9@Q!$s+-9A!#PN8!s+/lQ1@f;O2S9Bf7!$r]+f<!s2-2!sS09O2f5!$s/,9CO4f1!t&<<O2S9Df8!sv-4!s2-3!sS0:O2S9Ef6!sG,O4O4!#R/C!$ph92YDS9F!#M<U7Q7nQ5<!#L/&6S9G!#LwH!$t>%hO2S9H!#O?,!#QE$7!$t^,!%_z$9IO3!s;-4O1S9JO2S9K!#Om'O8!#PnC!s=9!u&K7l!tw<16O2S9LO3S9M!#Ts&?O2S9N!tmMg02YhS9O!wMV0!wM$B!$ptH!sS%e!te'7S9P!#TG_9K!xs0S9Q!#WUa!#U>0!#W7,9R!#UAY!#Tg9>O6!zdHgQ4>O1S9SO2S9TQ4}!$h5%3mO2!ve-U!una~!yz&!yh&5O2S9V!$h0$9T!uy+W!wraN!wr2X!#[%e!#]@+9Y!uyf9HQ57!un&V!#[%I!ttA9!yh,7lQ9H!#\$b!ye:?!yeC51Q5>Q!$~],!#6&I!u0%s!$n/&g02ZL!sv$!$oS$dO2Q19!#3o,O8O8S9Z!#\7&!s7'[!#\D\!#\<&r4__x!$kx$ri2s4__x!$l?$si2t4__x9!s4$ti2u5__x1!#OR$ui2v!s5$!#\v$vi2w!s5$!#A|$w!s+$ni2x4__p!s:%x!#AqM8Wg02ZoS9\!#Q1%9]!#FZ$f6!#Ia'!#<K$!&:g$!#FO%S9_Q!sP19^f:!sF/`!#YP'f3Q4=!$7_&f3Q5dO3O2S9a!s8&:!$6,%!s3$4Q1[f7Q5W!#^F%fAQ1Tf>!#34$!$7R%f:f<O2!$Li$!s[$?!#Q%$9b!#_<%<!sP+>Q2Q!sQ0=!s<$f!&@|&fHQ1Wf!#^6$!s['Q1[f<f=O2!$rq$!#TN+!s+/S9c!s;5!s+J!#`$H!&Zr$s!s+$!%;1$u!s+$v!s+$w!s+$n!s+$xS9d!$LX&p+02XO2Q3l!#LE2`O3S9e!#Ig$9f!#Q?'22!#Tq'!%W7'!#J@&!sB-VQ!sb+g!$;W$!sF&O1!s@$!sU,6p+02j!t@%2!t]$!#[O%f!sD1hO2f>fDfLf_p!$n3&Pp!$kl&Rp!$\z&bp!$JN%2POJ!#b4&y6__sat6!s6$yi2z!s6%5!s6$zi2{2z!%%5${i2|!sB%4!s6$|i2}!s6%3!s6$}!sL'~2H0!s2$~i302H!t$$3!$M[&!#c%'ap+02_!#c%']O1!y=/ei313H1!sn$31i322H9!s2$2i332H8!s2$3i342H7!s2$!tb$30i352H!u2$35i362H!s>%6i372H!tv$37i382H2!s2$8i392H1!s2$!t-$2~!s+$_i3:!uR%!sN%:p!uX,|!s+$z!s+$yi3;!sN%!tT%;!s<$oi3<5Hoff!u5%<!uq&7!%GS%!uV$!#xR%7KO2S9h!#wi+!#~i$9iO6S9j!#fa0q!sn&!#fa,DO2S9kQ27g02[LS9l!#wQ;N!#wQ%@!$#2;@!$/721!#Fp$mQ7|!~/%7}Q9kO!%Sf'!%OH+7TQ!%-j02;!#LV$nO2S9o!sL$!u4$9m!%P^,!#he%9p!#35'9p!%RZ$9q!t7/PQ1q!#gC%!uz+9kQ5!&4b%!s4%!tN2<!tN%r!#iy19!$E|+9s!t:&t!t:'+01nQ1!#iP&!%Nb$S9u!%Ne-2E!t73=!t7%vO2S9w!%Nh12!%Nh02Pp+02FO2S9x!sm3>!sm%y!#Q`$z!#}X%Q!#}X/GO3S9{!su,Qf1!uU+M!#Re$7O4S9|!$~U1f3!tK+SO3!ta$!sg%!$wP/S9}!$x61f4!t4$p!#[V$!$x0+2T!s^1~!%1Y2iQ23f5p+02Rp!#[L$!$o~+2!&yX$:0!sf&MS:1!{A3Up!$/{%:2!xT/:!%5h22CO2S:3O2S:4O2S:!%Y}%2Q!xZ$:6!xZ+:6!xZ%:7Q:2O2O2i3=3HmcpB113=i3>3Hpw!s3$>i3?5Hcon!sB%?i3@2WI!s2$@!t~$!%Qu&:8!xX0OQ9w!tw%7UQ9v!x5$:9!x5&P!x50FO3!y%-!yn&FQ!xj$!x='L!x=,::!x=2!sX&H!v'3@!yY$:;O2S:<p!$-@&R!x`0R!x$0:=!x`2!t%&I!t%3AO2S:>O2S:?O2S:!u=$!yf0!y-%!yf1:A!y-7!t1&J!t13BO2S:!s'$!xC$Dp!z93!yT%!z9/MS:E!%UkE2V!z0%F!|=$!%U6+S:G!%U992Wf!%U902R!$4z$!sE'!tX'1!tZ/H!x\&W!x\0MO3S:I!x_,W!uw&M!uw3E!x,%J!xt&!%U=$!xq&K!|03Xp+02NO2S:L!|00L!s|3F!s|%MO2S:NQ27f!$-n$:O!|&,O!|&&PQ:L!#6r$!{S+T!s+$!%Un&:Q!w$5:0!%Ub$!%UF+S:R!vu5:F!%UI-!}W$1S:S!vp+Vp!yU&!tk$T!sr,U!vs&V!vs0LO3S:V!v,,V!vs&!uu4D!uu%W!s,%X!vJ%!vr%Y!#IQ/!#_u%2Q4b!#bJ,bQ4f!#`D'!#`8+S:Z!#`62lQ1@f!t3$[f1!#_R,:\!%?bC!#OB9k!#OE:4O6S:]O7S:^!#Nv'!#ZLV!$+++BO3S:_!%N`24|!$0m60O3S:`O3O3S:a!sa&b!#Q}&!u$:5O6S:c!#\i$!#O\In!#N=6DQ2:!w'%d!{w+f1!#|x$:e!{j%f1!xr/f2!xh%fO2S:g!sP&hO2f4!#KP,!#Jc0!#J#%f!#F/,:N!s`&i!#Ew$:LO2!$'n%FQ5?O2S:j!s3%:Lp+02>O!#Gd$^!}m3!sY$!}B$!#@M$S:l!t1'kQ:JO2S:m!s?&n!}W,n!}W&oQ:kO!%?z&3@!v@$!%@$+2P!#<a$7p+026f3O9!sM$=!s+$>!s+$?!s_-Sp!$@{&4frf2fpflfkO;!sB$!%IY02!%IY$S:p!#A@%9wQ:8Q:9Q::Q:=Q:AQ!#7-+2Q!#3+:2O2Q!%IL+S:q!#3+82Q!~u$!~b/r!~b+!~R%:XQ5h!}~+s!y:0!}P-!}1E!|Ob!|A/:aQ5eO3S:t!{r'!{Wf!{M+!{C%:g!$+\$:u!{#V!s`%v!{#-!zrA!zX%:m!w1$S:w!zM,w!zM&x!zM~!zM5!%Gz9!|o+7TQ27Q9lQ7^!#L#$Q1[Q9o!$18/:y!u<,y!u<&zQ7T!u<$Q7IfpO6Q9hQ9iO6O:Q42Q7VQ7X!wT$Y!{H$!#@X'p+02OQ7RO2!s;+!$MC-O!$MC/Pp!#=D$!#Cc-O!$M@,!%n:$3S:{!wv&9x!$JQ$!&&S$2O2S:|O2S:}f0O4i3A1l!vY$A!tb$>Q5MQ1>g02]2S:~Q7Q!vj$!#V0$!$R:&!$Nn&O1!s7'Q7QO2n!vr%0020!vl$>!u<&:{Q:}!u]&Pf0O2S;!tH$B1m!tH$Bg02^Xf1p!$Vv%!$v2%@!s8'3S;1Q2XQ;!wQ%!sE+!tb$>O3S;2!sE$2!vV2P!vV0!u?$O!#LR0!vV/!&7y$;3O!%[q&!s]-GO2!vb/3O2S;4!#Du'Q!vR%Q:~!#>x%G!sh$\Q;4O2S;5O2S;!#IN$!ve%N!vT&!t`'!ve+QQ;6!ve3O2!$|W+!#N:$?O3S;7!#S6$p+02!#:m$!$Sf0S!uq0Tp+02R!uq+P!z~$;8!ut/O!ut%9O3S;:!uw0!sc$JO2S;;!uz$S;<!$X>-T!us3J!$Sm$;=!tC&!uO%!uW%!tW'S;>O1S;?!s='Q;=!un7i3C3Hk'pB113Ci3D2k'!yG$!&|C+!uv$!#<-'@!&xB&6y!${2$2QQ1=!v7&!uM%;<!x2%p!#JD%;@O2S;A!uC4!$n'$RO2Q!tt,f0!ts7pB0122Q3qQ5MQ5NQ5M!t?,!t#3f0Q;?Q;>!sl:b!#XS+!#SZ%p+02IO2S;BQ:?O2S;C!sF$E!sL&!s%%;;!#?8$;DQ:B!xT3E!#Xr-!s:&FO!$t5$P!$=q%O!$=q1O!sM%G!#Aa&!$#>'!#F#1!#Eu$l!zX$O2S;H!#}C-!#D\E!#;3$_Q:`O3S;IQ51O3!#o<+:a!$N>$!#o<&!#lQJ!u+,!vF1f0!vE$!#CR%!uX$JO2!%#l&!&+W,;!{T$K!sB%!#>x%!#g@/!vn+QO1p+02CQ:!sN$212^!#`B$!x-/QO2S;Lfv!&6q'!x#,B!t`%:>!w|+O!#9d&;L!wS1MO3!{=$@Q;!sk$!~L/TQ2!$\<$!~,+P!~,%N!#4{':!#4o-p!#X<%;OO2S;P!#YB&p+02R!{S&!s3$SO2S;!&{8$!z_%P!tQ$!#R?2TQ;>O2S;R!tH$!#NW+!#3Z%SO3S;T!#:x7!&|P&!tr+!v,%3!v,+!&|]&!u@$;Pf0!tW%3Ag02_8!$Zj%SQ;AQ!tL0!$G%$!s7&lQ;!'P^0Q;Q!s61!ui%V!t`$!t=$!sB4W!v2$!sB9X!sc$!sB9Y!sc$!sB9Z!sc$!sB9[!sc$!sB9\!sc$!sB9]!sc$!sB9!xe$\!sB9_!sc$!sB9`!sc$!sB9!#k>&!sB7b!sc$!sB9c!sc$!sB9d!sc$!sB9e!sc$!sB9f!sc$!sB9g!sc$!sB9h!sc$!sB9!{F$g!sB9!#p<&!sB7!{f$i!sB1m!sB&l!sc$!sB%!sV'm!s[$O2O!'Pg$!'VF-!s7$!'V?-!s7$!'V8-!s7$!'V1-!s7$!'V&-!s7$!'U{-!s7$:!&3w+!'T6$;!s7,:!s7$<!s7,;!s7$!'U_-!s7$!'UX-!s7$!'UQ-!s7$!'UJ-!s7$!'UD-!s7$!'U>-!s7$!'U8-!s7$!'U2-!s7$!'U+-!s7$!'T~-!s7$!'Tx-!s7$!'Tr-!s7$!'Tl-!s7$!'Tf-!s7$!'Ta-!s7$!&7I2S;UQ;S!#R$%:D!#?S'p!#5l$!#6X'!xT&Uf!%d4$!#6K$O!$S{%:CO2!#8h,\Q;@O2Q:C!#8?'!s<&OO2!#8G'!s|%!#C,-Vp!$Y[$S;V!#881DO2!#C4'V!tX&!#]z'!t`&!#8/'f:p!$|=$!#>25lQ1@!#c}$!#\sW!$0CB4}Q4|!$0C&;W!$5gC!$,L0S;!$1l+;X!#S2B!vu$DQ1VQ1Wf0!$#M'DQ!'Gl&5?O2S;YO2S;Z!#Ry-!#DF$Dp!#rt$!#RC&!#Ed,C!#Ed'C!#Ed%eO2Q:4f0O!#{\$_p!#o1&9O!x$$7!#:>$3w!$\2$`aQ;UO1O2Q8cO;!#IL4;EO1Q;9O3Q;AQ;TO4e!#<u+?!#H=$6!sx$O6Q;8!tE,Q:~p!#K;&QO2g02bB!s2%1O6Q!#kM$8O6pB013Cf4f0f3!%t5%k!#?B$XQ;7O1g02d2S;[Q5M!#Ij+HQ7wO2S;\p+02PO2S;]g02dNS;^!|''<!#n7%!s]/!#m1/f5O2O2S;_O2S;`f0O2Q;^!#F#%O!#H,/!&-A%2dnS;af0g02eLS;b!{r$!$&7,IO3S;cQ!sw%dQ1[Q;c!#Gl%e!x]$!t,+b!#D^&D!tp&;b!$`+$!sI$!$XR'f2f1O3O1S;f!y%%!s@,1f0!&hl$!se'2!|7$!t0%1000S;gQ;f!sF,3f2!sF0g02ei!tC%f0!#WE'0012!s-%!$3:$!$aX&;h!u$&;g!zU$p!s+$RS;if0Q;dQ;eQ!$d\1O!#yw$;j!s902O3S;kO!$d\3OO!$d\%;l!s>45dO3S;mO2S;nQ87Q;jQ;kQ;lQ;m!$b[EO!sp-!$c\-!#Fd%o!$c\%!$cQI!st/;o!$cQ%!$cF'24O4S;pQ;n!#LV%PO!#LV0!#L}%qQ8>!yP0KO3S;rQ2QfLO3S;sQ!$cO:!sE$!$TU%;u!$`~';vQ8DQ8GQ8KQ8M!$`<+!$[}'1!$`<,`O!$`</8b!$4E0Q!$_z'!$[~+!$_d0bO!$_d+!$\v+!$[]&O2!sy$!y~'Q!$_Z'!sG'Q!$_O7c!sD&S;!~7$xQ1WQ;!%G+$!$Z\-!sS1Q!$_B7d!sq+!#^p%;y!$ZZ3!sP1!$_=5eO!$_=3Q!$_8'eO!$_8;f!tK+z!s8,!sh,cQ!$_-'!sP,{eQ;{Q8V!$[^+!w7'8m!w00!$[>%O2Q8n!$^^1m!vz+8v!vM,!$Zq%!$^'>XO3S;|!tX&}!vO&}!vO4!sI&!$^';YO3S;~!vQ7!s<'!$^':ZO3S<0!tO%<1Q<0!vL2!sB+2eQ<2Q!$][=[O3S<!&<S%<!'XM$Q<4!vQ+!$]Q6n!wK'<5!sV&5!sV&!$]N%zQ90Q8}Q8FQ!#U=+!%&g-hQ!&Lp7g!$Y~,bO3O3S<6!%%d1!%%f:!#v}$f2Q4mO4f1Q!#X50!$SD9!$V6V!$Q:$!$|L&O6S<!$HZC!$Jz,!tAW:a!#Ye+4|Q7oO3S<8!tO+!$GAV!w]0!#;c&2O3Q!$E`'<9!$CU%4O2S<!%}S$@!%79%!#>M,3O2S<;O2S<!%mq$f2!#?K$<=!ss-!s+2!$B`7f0!ys%23!#ZL$YfM!ze0aO3S<>!%`w$W!#Ad%!#Ze$!$<K$!$?1%!s+$~p!$>}$!$o}'1[Q<3!u-0G!#Gw$!s@5p!#YH$!s$$3O1e!sq$!$>+$!$=n$!$>P$!$>z%!s+$!$>z$!$@B$!$=j$!$?R$!$>\/p!$>R>o!sD$<!#]4%_Q!#?g%aQ5NQ!#Ai4HO3S<?!w-&!uS%?Q:!wK$A!#Ai'eg02fJS<B!$%|/!sa$CQ<CO2g02fgS<DQ<!'i+%!tB'!sY-g02gIS<E!s4%Q<CQ<@O4S<FO3!sJ+Q!sE0AO4S<!&aM$;b!u++Q!sX%!s4+!sG$!tw'Q!#EF';\Q:<!s='p!#pT&7!&;@$!tm%^Q;]!#N1$!s4%!#fF-!#g_,f6O2S<HO2S<I!#f[6!#Mv$T!$3`-1\Q<H!xg%S<J!#fz;!%9R'RQ!#aU'!%=B$>O2S<K!t<&S!t1&S!#Gk'2?!t''LQ;M!#a;+NO1O1S<Mf8f5!}G&!#O:2!$,$[!#N^I0!#N^+<N!#4Y'<N!#3^HQ!#He+!#Ng$f1O!#Nf0!$&q$!~^5f0Q1Xf6f5!#em&O2!#ib,;GQ7uQ!%/G,C!%/G$;r!#9}%]O1Q:2!s@%!#bg'!$>N-SO2f1fLfxp!',j&!s=$;!%/F&!}2%!%/;5;8!%-u+<OQ!%-b+Q!#F#2;qQ;sQ!#Dy2NQ8PQ8QQ!$~C-b!#E,6b!#E,0;yO2S<P!#6--!#E0+c!#E09d!#E07d!#E0+;y!#E06d!#E0?!#C3&S<Q!#=y%Q!su&S<R!#Aa+!#C`2!#Ah,;z!#AM%z!#Dv9f!#Dv<g!#Dv>g!#Dv<h!sA'!s5+!#Ds7!sM'S<SeQ<SQ8V!#Cz+!vz';|!vs0!#CP%O2Q;}!vl1!#Cj'!ve1!#CG%S<T!v^&T!sg&!v[,!#Cj'!vT-<1!vT%<1!vT4!#CY%!vM0<3!vF7!s<'!#Dk:\O3S<!${0$Q<U!#Dh2!%'`%<VeQ<V!#Dh>]O3S<W!sT&X!u]&X!vF'!#Dh620!w@+Y!sV&!'>Q$!#Dh,8{Q!$zU-~Q90Q!$z1R!$uk@lQ1@f7O2S<Z!$uY-S<[!$u\+!s+$9Bf9!$tu,!$ug,!$ud4!s{$8O2S<\!$uR-S<]!$uU+!s{%Df:!s{-!$u]1S<^!$u`X!$riK!$tb@9JO1O2O3S<_Q!$tO/S<`!$i@C!tga!$tR>2!tg-aQ!$tI/S<b!#H++!$gNc!s+$!'g\$s!s+$t!s+$u!s+$v!s+$!$fs%!s+$xQ!$a30^!$a37fO3S<!'fs%!$a0'!'Ue'!$a05!sB,VQ!s_'!$a,'8O1O1!s=$!sR,6p+030!t:%2!tW$!#;X%l!sD1n!$a,'ep!&?7&Vp!&9n&Xp!&5J&h!}c$p+02V!$a,&!s+$y!#F3,!#H:$!#HL<1!$9A&!#=$$!#r;&!tg&!'A;$!$`K+p!#H6~!#H6&!u5$!$_X&!s2$!$_O&;M!$_O4<MO2S<d!$_O+!#C1%eO6!$_L8<I!$9G%!#EH&<JO!%l%$2S<fQ;!'0}%<OQ<IO!$^R2!$+c%!sr$<fQ;F!#>i%[Q;F!tj%!s[-PQ1q!#`b%!tL+1[Q;DQ5VO2S<gQ27!+CH:!%mR$!s$2S<hO!$Oy&;;!#oT$!#_e-<i!t]+<!&^1%<g!t]$!%t~$!#c5&P!',}32KQ:4O2S<j!$^%2V!$TS$[Q;VQ:!$n1$!$Rm&!$R]/!$]J,SO!$R@&!$]G7Vp!#YK$!$We,Y!$V_-!$]D7Wp!#YF$!$W<,Z!s[0!$]A;Xp!#Y6$!$Vk,[f0O2S<k!sc&M!we0!uI+[p!$,H%<l!$-l-!$aO$<mQ!wS-<lQ!#QT1!xt$S<n!v3+W!wh%o!wh,o!wh&m!#?$%13=!s+$>!s+$?p!$]24<p!wa0UQ<jO2Q:5O3S<q!$Gs4!tG%R!wT+S<r!$\a8NQ:!$?=%!$p'%!wb/X!w,/S<s!$\I8O!uw3!#Tj%p!x_3!x&%!x_0S<t!$\@=P!t$3H!t$,!y+0!xJ%!y+/MS<u!$\7F\!x~%v!$\71!$\4:]f!$\41!+%|%!sE'!tU'!$\4,!wc&]!#U>/S!$ag-]!ue&S!ue3K!y`%wO2O!$\-1!zu9^p!$0J$S<x!zu/!$a|$<y!zu0!$h}3L!vz%!$\?+<z!zo,z!zo&yO!$\<><{!w,5<k!$\<2!vz5<v!$\9/W!#5G$|!vu+\p!yN&!te$}!vx2\!vx0RO3S<~!v2,\!v{&R!uf3J!uf%O2S=0!$\3+Q8>!%G3$fTO3S=1!#mi,k!#nX'=2!#nX8!#K~'=!%T/'!#LV'2Q8?Q8y!#PI-S=4!#PL+i!sb+5!#PO2j!#PO7!%E6&O2Q8x!#La+S=6!#PR+!%EZ'=7!#PU8k!sG+8!#If$=8!s{&!st'9!#PU+!sS,:!#nb8l!sG+!%_C%=;!#M</S=<!#Pm+!sS,=!#Pp5mO!#Pp3S=>!#Ps+!sF'S=?!sd,<5!sD&n!#Pg+S=@!#Pj/!#j:'=AeS=BQ=AQ8VQ!#M=&=C!%N]8^O3S=D!wL0=D!wE'2V!s3'S=E!wP/FQ8Z!sA,G!%Nf>_O3S=H!sP&I!wR&I!wR2JQ8]Q!sL+K!wK09g!w9%9g!w92LQ8`!%$,'=M!#QU0>!w'5NQ8a!s?'S=O!#Q[;bO3S=!+37%=QQ=P!si,R!w8&!sE+SeS=TQ=S!#Qd>c!&K9%S=U!uu&!%Nj&S=V!#Qd86!x:+W!sY&W!sY+X!#oQF!$gC5e!$gC%S=Y!#og'92Q4aQ!s7%!%Hi,=Z!$HX7!#PZ$m!'<7/=[O4S=!#a]C!#niD!%nh,!$gG\;IQ5DO3S=]!$^++<8!$fx$=^!$Ia&!soF=^!'#P';!'52&!%84$!#oW_<9Q<:!#;%1f!$Em%<;O2S=_!'8S$=`Q1[Q<=!$N8$=a!#:O'=a!#L%$=_O!#c`-!#oFF;!#oF$afU!#NW%3p!$?+$fQp+01_O6S=b!uC$!#oEB!#=:7m!{R%2S=c!#=:-O!zt%d!uN&!$ip%Q=c!#:U2[!#:S&f!uk&g!uk,!'&E%=dO2!#Np~!#Np%!uV9]p!$Ky%=h!uV/!'7o$=iQ<hO2S=j!uV'hQ<wO2S=!$j[%=l!uD,l!#?Z$=iO!$bp<V!#I_$=p+02<!$bpH!s'$:fxf8fvfrfq!$j?8P!'4r-<jQ<pQ<qQ<rQ<sQ<tQ!#E3+2Q!#A+:2!$j</!#A+82Q<|O3Q!#@b5!#@R$=0!$j6+Q=1Q!#?`1=3Q=4Q=5Q=6Q=7Q=9Q=:Q=<Q==Q=>Q=?Q=@Q!#;&$=CQ=FQ=GQ=JQ=KQ=LQ=MQ=NQ=OQ=RQ!#7C'!#6h$!#6;B!#5O,!#5&~!#5&I!#4t2eO3S=m!#4tNm!#4t~!|3$!#4W'5dO2S=!$rh+=n!#4WRQ!#4+O!#3P$=f!tG&!#Q:+=o!#33~!#33:!~W%=k!$nA$=!%85+=p!~L~!~L:!$n>B<K!#MH';C!$;h/=q!u/,q!#M1%KO2S=rO2e!sg0!#\^$<!+Xs$2Q!s_$!sL%!$\{%<dQ<eO6O:Q:~Q;`p!#Vw$!$D_+i3E3NEk!uN$Ef0O1i3F1s!u1$13F!u1%12k1112K!wC$FQ7Rg02giS=s!u$$p!&<A'Q7QO4O6Q7SfkQ7RO1!$E?&!s+$DQ!&6V-WQ7@!&6V%1Q7{Q!%?`:!%<Y$7>O2S=t!$qf&@O1O1S=uO2S=v!%>j-=tO!#_>2!%>J-=vQ!%>9&9q!sS/!%>-6!t=%7?O1S=wO2Q!%=_&9t!s`'+01nQ!%=D'!%<z$9zQ9|Q9}Q9~Q!%9]-!$^8$!u>%xQ!sw$!%8|&:7Q=xO!#ZHJ=y!$|691Q1?Q:GQ:HQ!%1t-!%1Z$!tG%z!tG&!%1A%:PQ=zO!#Sx>={Q:RQ:UQ!%-z1!${zO!$$'9:]!$6$C!$Oc-S=|O7S=}!#7rB:c!#7:F:bQ!'Sw04|!%VR%7>O2O3S=~!#7P,!%,Zaf2Q;YO2S>0Q1qf4!w_&:h!'P7'1!wf%>1!#7K/!$}:@=z!&%s$>2Q:!#es&Up!%Ct%>3p!%,3@!%+n$!tD%4!y+$S>5Q!%+q&:oQ>4O!%+f~!%+f0!%+V-!{F<2Q={Q:qQ:rQ!%'H^!yXlt!yX+!yBm!y82u!y8%!y-M>2Q:vO2Q!xnA>5Q!%&|&:x!xX~!xX5!%&qCWQ=uO2Q!%&U&:zQ7WO!%&J7O4O!#>|$@!&Q@+Jp+!&T|%LO3S>6!&N:-fi!s4-1O6Q26Q>6p!$xp$fm!s/%1O6Q6JQ>6!$Z&%KQ25Q7]O1Q7ZO!&e#+>O4ei3G2PD!us$Gi3H2SL!s2$H!$U5$n2!uQ%000121!$U3,_i3I2H!s^%I!sR?212N!sX$ifaf1f5O!wJ$!$\P'3!%bM$~f0O1p!#AW%!w+'!s0%n2002!&iz$!w7$1!&ez+!&n7-71!&gV-!#A2$p!%#g$!u{&>!%#M/?!sM$O2S>7!#@B%;O!%&C1:O1O1S>8!vP%5f^!&Q7+012QQ6z!tH$!+-g$!t`$7!sh$p!#Ci'2i!sQ$c!s+$d!s+$!&l&$f!s+$!+1z$h!v=&Uf0fSfIfEfAf=f9f3O!z^$!$]h+6hO1g02i!#fH+fUO3S>9!&th/kO3S>:!%,Q+HQ>9Q>:O3S>;Q2XQ>;O1S><!sG/!su+VO3S>=Q6qO3S>>!sT$>O1S>?Q1q!$Du&!sU-W!$A6,!#bL$3S>@O3S>AO1S>BQ1DQ>A!{},!#]^&fWO3S>C!#_;$6r!#DS'6!+]F%>CO!#Tl$>DO2f0Q>Ag02j<!tP6XO3S>E!tS0nO3S>FO3S>GO1S>H!tS$G!tS6!sb$!#ar$Q!&w&,6s!tS&!#tO$>JO2S>KQ42Q>GQ>Jf!'+6&>IQ6sO3S>Lf4g02jVS>M!t$%!zW-!'#V::!&z5+!#fc$!&uJ&!zw$9Q1Z!%Bl0p+01i!t^%!&yw+!'$,A2O!'C_%!&wV&RQ2Gp+01DO!&za2=f!'dc%!#f{$EO1Q6kO!&zQ+6mO2S>OQ1TQ6C!$'I'1!&XC$2Q6IQ1TQ3op!+1?$!so,!',I/7O3S>PO2O2!tJ0Bp!%/=&!}Q'B!'Ak&!#Zo-0!ut%Q!#|N,CQ6PQ73Q27!%aI&4O2O1O4!y?'=fdf:!$cq&!yM/eO3Q6!%l^'Q33Q6V!wG'fgf=O3i3J2E!#E#$Ji3K1E!s1$Ki3L3NEa!s3$L!#FT-i3M3LR!s?%Mi3N3Sa!sF%Ni3O3Sa1!s3$Oi3P3Sa0!s3$Pi3Q2C!sY%Qi3R3Hr!s3%Ri3S2Eg!s2$S!t,$qp+01o!ytC!$KI'f1f0O4S>R!z+&!,AI$6|!yz/<Q1Z!sW,2f1O4S>!#vY2!zW$2S>!'%pJ!sw,3f2O4S>U!zB+?!zB1GO2S>V!zE2!sf-4f3O4S>W!zU/H!yd-Q>WO3S>XO!'&64!sk,5f4O4O3S>Y!~<+!sK56f5!sK%!'>d%!{D+!&e\$!'&G5!sb,7f6!sb%!'>M-!{q+L!{q/L!u3/!sg+8f7O4S>\!$Oo%!t9%7C!{r,E!sR,9f8O4S>]!|&5!sc$!|#-F!wW6:f9O4S>^!#|@-Fp!$vp$!#;G%B!ue$!|\+!#;N'A!v#%!|h1g!t%,;f:O4S>_!|x7h!$S%6f<f;O4!$][$!}7%@!v:6=f<!sK&!#6WMK!'1f,j!ztB!'6z'L!'1V,d!#5s3M!'6z,eO1Q!'6m%!'6U$!'6='g!#5b&D!xo%fi!xl'!s0$!'6:%!v]+7!u^,FfE!u^$!vZ'6N!vP6GfF!vP06R!vP6HfG!sK-=f:!sA,IfHO4S>`!#do$3J!#4}$!#4v+2c!s+$!+4J$e!s+$f!s+$!$qj$h!s+$ifj!wOCQ!#3{'N!wP-m!#3FJ>S!#37'O!w[-g!w[4PQ>U!w\+h!~w0U!|[$!~t'>X!~Z+>Y!~@-fj!~=3>Z!}{3fl!x2+lO1Q>[!x20Q>\Q>`!{[6Q>]!{\8JfI!x20!u%,^!$[]/!sV'KfJ!sV%g02k6S>a!{o+O2S>bQ>_!sR,Lf:O4!s5/KO4S>cQ72!t/$b!#yj%>dQ>bQ>df0f;O1i3T2f0pB013T!~,-O3S>e!sr-O3S>fQ>aQ>dQ>e!s%$f!t#$HQ>d!t#'g!sD$gf0f<!#I0$!sy-O2S>hQ>hQ3wQ>gQ>hO2O6!sh+Q>hf;fLf1O6O6!s>&@!tu$ff:fKf0!s<$!w9&_Q>cO3!#OL$J!s+$K!s+$L!#H7Li3U2z!ul%!#[f$J!#L-$i3V1p!#ah%V01012112K12Pfhf^fZfVfRfNfHf2!sU$:!tQ9!#PP'B013M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#^N$!'s\$!sD$2K!#Me'!tX4p!'Mu&^f|fxftfpflf]f\f[f4!s\$=!wB&JQ2XQ>LO1S>ieQ>i!&S/-fYO3S>!&PN&!$'M2fZO3S>kQ!$'J->k!#~n%!|5$!s3'!$$W&Q8Z!s;'!$'A0!$#T%2!$#T&!sU']!,5X&!$/E0d!}_%!,1l$!sU-`!,2H'!$sF6f]O3S>!&RH7>!&RH3gQ2f!sH,Y!,0Q'1@Q2l!t#$V!#?R-!v?1N!#F],!$3'1!+fj&!v@%!s:1S>mO!$\f5!+gE'!$377J!sc+n!vc%>n!vc5!sP0!$318K!sn+!#o9%>o!$\u9!sP'!$3'5!+gG/!v},!sC2!$\u4!+g6&S>p!s8,!wE0!sM0!sb0N!s;-!&['1=!$/$%!$3I8>O3S>q!z}1q!wc-!s3+!z}0q!wR9!s~-?O3S>!#QV$S>s!w[&s!w[4!sI&!${{>@O3S>!%&f%>u!w]&u!w]4!sI&!${{;AO3S>v!w_7!s<'!$3Y:BO3S>!'I[%>w!wW/!s<'!sZ5C!w;'1@f5Q8rO!+j1$!%9I%!u|%f=!s?,TQ1Uf8O2S>xQ1Wf!$;5&fE!sI2!%Wv$f@!wh'8!#Dp3qO3S>yQ9{!#;~&g02kTS>zQ>yO1S>{Q>zQ9{O1S>|O3S>}Q88!sa%!sp%O1Q>z!s`%O1!s?$HQ!&nv'>zf1!sG$f!&nv+H!&nv'l2!&nv&pB!%4?,>~Q>yQ>{!%22%>{O2Q9{Q>|!s7'|O2O<fIO4Q>}!%4J2N!%4J$?0!s902O3S?1O!%4J3NO!%4J%?2!s>45dO3S?3O2S?4Q87Q?0Q?1Q?2Q?3!%3TEN!sp-!%4J-NO1O2S?5!%4JP!st/?5!%4J33O4Q?4!$o;/g02lSS?6!xW,tO3S?7O!%4d&>zQ?7O1O2Q!sK-p!%4_%?8!sN08!$D$$!$'y+f1Q8|O1!$&p2!s%%!$9d+!&\U$>!&^H3!',b,7f!&\1'!sX,=!sa4!'-<-aO!&^z4a!&^g$?9!$;<$?:!{T$!tXE!'/3'f!s~/!tX?b!ta-]!sX+!t?'!%+nB!s+$=[f6!s1&7h!$eq0!$gA14p!sE/!sQ2!%}d,!$fK~!%,d'!$db74@O2O3Q9V!&[l~!&[l0!&Wf-<aQ9L!tIN!%/?V!t>%!$z]+6!uVD!$j7?L!&Uw/!sraV!&Vk0?;!$B5e4|Q57O3S?!'6=0!saG50!sa&=!%N?/!&S8&!$jTbQ!#3r4!&Pn'2!#?y'f6O2S?>f3!#?j,!sM1?>!,o]$!sC&!s@&f3!%2j,!s;&6Q1UO3S??Q?!$,C+f!%9=$f!&<t'f6!s7%5O!$5S4!s+5!$5e7!s+$!&O@%f0f=fKfJf<!#>a/PO3S?!#Jg,zO3fBfPfQf^!#CX$!$h?$^i3W7__sat1!#r`$Wi3X!s7&!$5R$X!s='Y5cstr!$6,$Yi3Z!s5$!$5|$Z!sr$!$i3%i3[2E!s>%[!#s[&!&KY$\3H1!sf%\i3]2!sr&]i3^2q!s2%^i3_3H1!#w&$_i3`3H1!$7;$`i3a3H1!$7N$a!sk%!s+$1i3b2!tV&!$8s$!sD%!$7x?2N!s+$`!s8$!$8+AO4!#?X$3Kf0O1Q>Bg02m6Q>HQ>Kf0O3i3c2NE!sH$c!#z,'!$4U:1qQ><Q1DQ>;!#ok5!yT$!,CZ&!x;,1kO3S?B!yW'Q?!+3?%?!+j+%O2g02mPp+0!+F=&!#vb$!s0$6!#vq'5!#vq/!s'$4O2S?!$85&!+jo$?DO!#vt,!$kN$?EO3fVfUfW!|W$!&#&$!%}F%!%SZ$fX!%vz$?F!tB%2S?G!tB%!%39$8!s=&!%yg'8Q?F!%}N61E!%4~$7!#q2+Y!}c$\Q:!+rl$?HO2S?I!w[&BQ!%Ug$?GQ!%UH'1Zp!&L2$!#j]0f!se%JO2S?K!%Uj/?Hf!%UK11q!xO%Q!%986fYO3S?!'J5/1oO3S?M!%8p$1[Q>jQ:fO2Q1[Q6t!tW3g!tW%N!x&%!tE$f!#]`'HQ?LQ?MO3S?OO1!%V|%!%8c$!tZ'f0!%</&PQ7!&H=%6xQ>!sw$S?P!%V_03w!sh%O2!u:0ZO3S?!&Mo00O3S?RO2S?Sg02o!t?'?S!%W3/HQ2K!s]01O3S?TO3!-JT&!u@-QQ?RO3S?UO!%WG&<BQ2KQ?TO2S?V!%W+0oh!sW&2f0O4!$==%!|a$Q1DQ?O!|?,!#X~&6t!{z%6uQ>j!vl&1DQ?U!sQ-!#XZ%6!&1p+!'pa%S?WQ>k!sZ%!xS'?VQ!v]+!#yR%HQ2b!ue02O3S?XO!$=',!#X%&!#6~-3O3S?!#oP+?!#ct%>l!t?$3qQ!#Ml,!}@%3S?Z!s6$!z0,f0!sJ05O3S?[!yz+2j!yo/!,xc&S?!'QS$O!s^2]!zD3m!sT%^O2S?_O2S?`!yN/KQ!%^63!z8%!sM1bQ;hQ;if0Q?\Q?_!#P@,hQ?[!#e3'>zQ2hO1S?aQ>zQ?[O1S?bO3S?c!#P-?>~!sn$a!#M&%?aO2Q?[Q?b!s7'bO2O<f2O4Q?c!#OB2<!#OB%d!s90!x+$e!#OB4<O!#OB&f!s>4!#OB$gO2S?hQ87Q?dQ?eQ?fQ?g!#NLE<!sp-!#OB-!'tO$?i!#OBP!st/?i!#OB21aO4Q?h!#OB%=O!%\c0!,Rm$?j!#O&-f!wM$k!#O#/k!#OO69O3S?l!sN0l!#OO$!%]X0:O3S?mQ2Qp+01@O3!%]X;;!#Wk%!#Y]+!$mu03:Q2QfS!sh:fhO3S?!#_n2!$nS&P!#]G'!s^%!s;'O!'?C6R!#^X&?o!#Bo0!#b_+QO!#b_8R!#b_7!sw'O2Q?o!#bM6!sG'!#bM8S!t^+pO2Q1WQ?p!u]2]!sP2!#bM8T!sn+!$Nx%?q!#bM9!sP'!#bM5UO!#bM=UO!#bM;V!sA'!s5+!se,!$nX,!sM'S?reQ?rQ8VQ!,V6&!#j'4pO3S?s!w70?!#a'&Q2V!s3,!w8/!s;&!w103Z!vw%3Z!vw4!,T}%!#ai:frO3S?!#af%?!#af%?!#af4?!#af=fsO3S?!#ac7?!#ac=!#Z1$!#aJ%?w!vm2!s?&S?xeQ?xQ8VQ;r!vf2;t!vY0!%gd%O2Q;u!vQ1!s@&!#eW>MO3S?!,kZ$S?z!ze&z!vl4!sI&!#eW>NO3S?{!sp&!$S;%?|!vo5{!vo=p+02OO3S?}!vr8}!vr5?!#ci$Q?@!ve3!'OB%?~eQ?~!$qq2!'Ed%S@0!uh%@!#eC&!$qa3!wz'|!$r?&@1!sY&!~y'fB!'A>$@2Q<Rf3!'?u%I!'?u/@3Q90fJ!'?i$@4!#_#5!%bK2!,0%&7bO!'?I'eQ<6O!'e9+!#]|0!'>F-!tw%5!$rn%!s?$@5!%c;%!t264!t2-!s:'9=O3Q4g!t=+!#]|@!,0\,!%cq%3Q4p!';@F!&[t<=|!#XuD!#X=V?!'ax0!#^AA8!#Wy1!#ZW_!'1M$9H!#[KI!+w$,!%epb51Q5E!#^o+6!#Z6`Q!z{2;Z!#Xt+!{}%!$@H$TQ5R!%Yf&W!'cM&@6Q1DQ7vQ1Wf6!&%m'!~/$1[f4Q;!-%/$!'+i$!#G;'7O2O2S@!-FR$!%f99!#YeI!$v'&1j!$v'$PQ;|f[Q4CfZ!+ED$Np+02HO!#V;$!$hx$!%C$$!$g5$!$hx/!s+$a!%fK/!#3:'{O!%fU0TO!#LH%[Q8fQ<nO!%fC$i3d3H!#ZT%di3e3H!#ZP%!$iN$!$hd$!#X0$!#X~/!s+$!%Ee~B213Y!s+$!#[^/!s+$[!ui,?\Q?_!u@$O!%gI=fQ@!,'L&!#8<,4O3S@8Q>!v9'!%eJ$<BQ?ZQ?ZO2Q<DQ?Z!$SX$ef1O6i3f2PGpB013f!#Zk%!$RE01!$Rq2!#Zi%!sD'!$Up/!#Uj5!$0,'Q>EQ1[Q>IQ;KO2O4S@9!$3F6Q>FQ!$Kf$?J!sM%:!%h/3!s`%!s4+:!%h/8?FQ?K!%h/-6p+01]!%h/0?G!%h/11E!#Z`'!&2w$7!#Yi%!+1e%!#ZH+:Q1ZfZQ;!&/K$@;!#ZR1@;!#Vh-1>Q?IO2!#YK$!s}$!$lF-Q7=!#]6%6p!+;{%28O3Q?FO2Q!$l$$8!sD,Q?FO4O6i3g3Hk!$2A$gi3h2!s2&hg030I!sU/DQ?EfVfUp+01SfT!#Lt%2!#Lt12O!'{[J!'{P'!'QU+bO3S@<!#<H+!'z]B!'z3D!'y^D!'w^D!'w1D!'yj,!'t@b!s+$!%VR$nS@=!'t0<EQ!,P9$[f4Q<<O2O3Q@6Q>xQ!'s'g@>!%jb&1f!%jb$6s!#7G%@O!%jP&8p!+K+%@?!sO%!xq%4!sG026O2S@@f1f[fcfsfwp+01^!%jnC!#dx'!sy$5!$HG'!%D7$@A!%k4+@B!%k4-!#WM$>?Q1DQ>>!#g+5VO3S@!$YF%!#5K,1lO3S@DO!#\A&@!%;j$Q@C!}O%EO2S@FO2Q!$Z|+@Q>zQ>=O1S@GQ>zQ6qO1S@HO3S@IO1S@JQ1DQ@IQ!sb%KO2S@LQ87Q>?Q@FQ@JQ@Kg032HQ>>Q@I!#ZIB>=Q@G!#X1%@GO2Q6qQ@H!s7'HO2O<S@MO3g0331!sy$E!tK%Q@Mg033ZS@NQ@EO1O6O6f0O4Q@L!#Zs23!#Zs$@O!s902O3S@PO!#Zs33O!#Zs%@Q!s>45dO3S@RO2S@SQ87Q@OQ@PQ@QQ@R!#Y}E3!sp-!#Zs-!xk&T!#ZsP!st/@T!#Zs3XO4Q@S!#4}%4!#4}14!#ZK&?L!#Z;/L!s>+R!s>0R!#ZS&6xQ2Qfv!#Z@=!vu$!%jX%@VO2S@W!#MC&!%rw=!{,'`O3S@X!&:%%!#Zb8aO3S@!%jK&!t%'!#Zb&!,|a+!#Zb,I!#Zb0>!#ZP;J!#ZP9K!#ZP7K!#ZP+>!#ZP7K!#ZP?!$;}&S@!#VW%@!#VW4!sP1!#Rp/>!$~=%>p!#Z>9M!#Z><N!#Z>>N!#Z><O!#Z>0O!#Z>9!sM'S@[eQ@[Q8VQ!#_[%!vw,3@!vp03!$8M'2V!s3,!vq/!s;&!#Z10!&KD$Q3C!vX4!-:D&!vQ/3I!vQ%!-7v$!vQ0!-8^&!#Yq7lO3S@\!vP7!s<'!vI/!-6Z&3M!v;2!s?&S@]eQ@]!$@b2D!$@b37z!vA07z!vA-!s3+!vA/!s;&!vA&8BQ1WQ8A!v94!+#q%!#YV>GO3S@!+s-$S@!'xq%@_!vT4!sI&!vT0<?!vG7!s<'!vG/;!$IJ%;c!vG2!s?&S@`eQ@`!%L9>J!#Xx'a!|R&a!vC'!#YS:u!sY+b!sY&b!sY'@2!vV$U!vV$!%zD&!#Y\$@3Q8{Q@4Q8Of6!#Ym%N!#Ym-Q90fO!$9h&!'rRR!$7t,!#Xk&!'r7'!'r+'!'qy'!+Ab+eQ!'q`:!'qE'!'q/'!'py'!sn+!'r^+!'q3'=O3S@c!s=&@<Q!'pR:@d!u/&@d!%Ng/@e!$9J7<[f2Q!'o`5!%xp$!%x[$B!%yx-!'oQ,!'oG$!s1%D!sJ1!'oT\!%xrjSO1!#U{$!'n@~!'n@L3gQ4?!ta'!'n4MQ!'llD!'k=D!'iqD!'i-D!'hYD!'h+D!'n9,!'d,3@fO!%{]~!%{]5!&'2N_Q9`Q!'b-'3!#]/$;_!x=$1Df@Q1Tf=!'ay09f;!/,q&!s[$>Q!$cB$W!/-Z&9bQ!'`q~!'`qS@g!%~d-L!%~d'!+-L'!#@2&!&QV'@h!%~W,;zQ8k!$qW+fO1O1!sb$!sZ+<x!t#$!#Fg%Z!#Ns'!&rm&f?fKfVp+01Bp!->m&Ep+01Fp+01Jp!'`C/!&gw%!%~7,!%{z%!%~=$!#`+$!#`>B!#N8$;8!%}z2d!s+$!#__~!#__J;i3i!'_0$!sf%i!s+$!#_u5i3j3PG!tK%j!uO&?D!%~o4?EO2S@i!%~o+!$7y$@j!%~o:!#Rs%fWO2S@!$0L%@A!#?_%BQ@!'^872NfNO1Q@CO2S@l!s;$!#g@&0!si11[Q@A!tu$f0!sp+!-/L-!$:<'1lO2S@mQ!$-v1!#;=%nO2!t5/!tS&OO1Q>!tS$o!zq&p!',\-!#OE%!%L8+@!%L8%@o!tZ8Nf}O1Q@DO2S@r!t=,!s{$Q!-0o2p+01e!tk%s!#VL2t!t@,t!t@6!#VO$@F!t-2!tR&~O1!%0g$!s~5u!s~,u!s~/f0Q>Bg0348S@vp+028!#c7%@@!#Q--S@w!$yY5!'cy%O1S@xQ>EfPp+01UfZfLf0O!%c&,@wQ@xO2Q3of!$&z$1TQ3fQ@!%wb$!w`0!xC$9!yo$!u9+!++x$@y!tP64!${''!t+$Q!t+'!v-%QO1Q6vO2Q@y!t63!-C_$>kO2S@!#HQ%!vh-p!-Jv$!$8[%!x$1hO!#hY$!tj%6!tj%{!v},{!v}&z!v}&!uR2!#eM&!sf1|!uR65!uR1!#T~$!&vm$!sq%;p!+y[%@}!z1$!t7&!{'+!-eb$@~!t&67!x$+A0!t,%TO!#G>&P!zl%!t2-1O2Q>NO2SA1f^O6!uI,A1!t9&7!t9$A!%#n66!u=1S!u=4<!v5$!}\%!%%@$=!$3W/3O3SA3!uO/9!sj$!t9+6p!u@%4!&xp'^!u7,!t+$2!x55!$>E%SA5f_O6SA!+fC&<Q?X!uQ$5!vd/QA0O4SA7!u/0=!tl%2SA8!wF/!tx%>T!xR+:!v;%9!v;69!wN,:!v>%V!wN-!%,_,EO1Q?YO2SA;f|!wI/1[QA;!uS3k!zb0!-i5$A<QA4!t2%U!wJ4>p!$I[$!wJ,?Q?!uC,?^!ss+;!wB1>8!%,9$!u$5FO1Q@8O2SA=f}O6SA>!t$&>Q?Z!u0'=!vF4QA:O4SA?!tm0?p!#eP%1!&`?%Q6~!#6U7n!xB%@!$f|'Pfb!ta,GO1Q?]O2SAAf~O6SAB!st&>7!t\$A!u_$O3SACQ81!w&01!%4=6p!$MM$SADO2QA@O2SAE!uB&!$=K$A!&:[$SAGQ!->O$!#3,'AF!#?A$!s='SAHQ8!y]%!y`%@!$}y$2R!s4%Q1@Q@NQ1T!$iR%!%GM$!$iR&AIQAG!vr'E!sc/!t\,!t3$J!sB/5HO1SAKO2g0364SALQ1!#Fb4[!tY0!s19[!sS&3wQ1@g036!&Xe%g037=Q1[!u&&4!{?%3B!s^$KSAMQAFQAJ!#e/%AJO!#~#&!s=$O3eQ47QAKg037a!#e1&!s%$27Q27!t\;?!#f#'!#k]$!s>'vQ5!#hs&5!#hs$ANOB!wH&!s,+!sF$!w\'!$Db%AH!$A_,?j!#J;;!$0s2fQ?9O3SAO!#s<1SAP!#Sz1!+n\$!$fQ3<Z!+EI/!&NB,!%|/-!#SXE!$`-E!s+451Q5=O3SAQ!s7'!'c^-9!#V\%7lO3SARQ5IO3SASQ4}Q9I!$bdgIQ4}Q!+jC'!#P/+!$1J8!'dy99O6SAT!t8A!u+%!+kU+7!#Q#mn!#PX<!#3d/f2f3O2SAUQ7w!$a&$SAV!zf$!$aG%f7Q5!#o`$f9!sb,5Xf7O2SAW!#3T$A!#`{,!#OwWn!#@?/Nf[O1!/&d$!#AX6K!#5a1!{R$X!#<Y321!#:+/!#X;$2Q3o!t+%!s;'!sP$QAX!t'/y!tR&f2fAO!#L~$^!#LJ+2~!#CZ2XO1Q@XO2SA!$B|%A!&Jg%AGQAY!#8j$Ze!sb$SpB213@p!#N-+!s2+!%{7+!#Dw&RO1Q6oO2Q@|!#<#'!#BS'48Q@~!#Ar,!#A[/!,Gc&SQ2TfSO1O1SA[O2QA2O2QA6Q!#?9'!#?&-2NfV!s[+V!%:P%A9!#>V,!#>D+41QA<O2QA>QA?QABQAC!#4[%<!#sG1<O!$%F;1@Q!#4A?p!&Ze+!$<n%7Q<Z!#`\I!$m2G!#^K%iO2SA\O3SA]Q4}QAR!#3Pf!$mN$A\!#3PI!u#F7s!$nP$A^!tt1AT!#3C~!#3C2f0!~z$AV!#?<&f!}^%!+wA$!|$'A!&cr%AWO2f9!~|m!~h/J!~h28O3SA_O2Q>Q!~V+!,2b$!%mK%Q!-S<&r!~j$4Q!sK,p+020QA_!t%/r!sV&f4fJ!~f1Q!~-N!%f>8!sL$!%=2$!$az$>DQ!%\'$>J!#3f2QO1Q>jO2SA`!#5h7AO1!$bJ$?N!#Qt1A!&6=+Aa!#P0$A`!#P0%!$be'2RQ6x!sN+6!+cV$Q2!%Y4$6yQ!$bB$1HQ1!%Gz:f0!%Gn%!%US$40!#G,%KfPQ?Xf1!,SD'!%H^6?X!%\$/3z!'Hm%!sT9A3!t90!sL+!t,+f0!%I>%VO2SAb!tX&Q!s='!#LD$2SAc!vX%!th0Ac!u2$!t{0!s['FO2SAd!t7/!-ml&XO2SAe!$eH-!w}%YO1Q@YO2SAf!w}8I!z}27!-D<6o!#:d/!$^a$A!&8n+Ag!xD&f!#<q+f!,t-/AdQAb!uJ1>V!u0&WO2SAhO3Q!,U8$!sC$2G!ur,;!w>$G!,U8%1I!,U81N0!#F|$k!vD,HO2QAe!,U3&!s:&fX!tN%!s5%IfY!$i4&!s7%JfZ!&7=$2Gf[!tN$!vf1\!vF-fdO3SAiO2SAj!vs4!|V$?m!#>I42!vc0@!vc%k!vc,k!vc&jO!#^2&NQ6y!tm&KQ!-sQ5p!-pv&MO!%P:0E!/@~,1O1Q!/@q&TQ!/@H'2!#<~$lO!$pc&!/,+$3O!//2'Am!sW$o!02c$!sr$4O1Q?nO!#]P3!,w>$3@O2SAn!v055O1Q>r!v05!$K?$Ao!v3+E!v3%!&1t+A!&1t%An!yp&12ci3k3NK!'mM$k!s9$!%Tl$!%Tf%i3l3r!,cy$3l!vQ8KO2SAqQAq!vT2Dfd!vT'!vx%1QAi!vW'1[Q3!#D9%!#l='!/'d'!v_,p!$,h&!/4=%!%^X&OO!#Uu,OO1Q3:!ve+!$7K&D!-mG02D!-mG%!w00p!$e@%!w3%r!~28Q!w6'!vy5!%ld+A!+Ej$QAr!vy$+01i!tI,E!&fL4@!x+38!x+%tO2SAu!&fa2K!&^}$[Q7!+>z3!-sr$AvO!%`M+LQ!,Ct/!&fv,!/47$27Q7[O1!&f{9Kp!$^a$f!&b?+Nf!&f{B!,I}&f!&aw+Of!&f{GMp!%+i$!${U$!+E2'!wn6XO1Q?sO2SAw!wn8XO1Q8@O2Q9y!ug+L!wn%!#;Q+Ax!wn&w!{i'!&30CAy!wR0JQAu!wS&EQAt!#[+$!+Im&!$zE0AO!%d[,K!xh&AQ!ws$!tp'GO!#^D/!#`^'F!#cs'4SA{!&g<8CQ9n!&e=$!,PE&!w{-M!wF/SA|!&g<8DQ9r!si%!xf0!+Q0%!si1}!&g&79wp!xo3!&aE$!xo/MSA~!&6_/!&ff9!-ne$B0!&ffIRf!&ff1!#3J$!&bo&R!tU'1!tW,!wo&RQ<!%jD,R!';7$!&f:'!wU5M!wU,!zY6[O1Q?vO2SB1!zY8[O1Q;cO2Q:?!t5%!#pZ$B!#}a'QB2!zV%B1!zV+!&9?6B3!vX5;0!&f9DB0!&f9/!+'E$B4!vH+Q!x]'!te$5!vK2QQ!+Qs/!yQ&GQ!#491!'<H%O2SB6!&f%$!vf+;3O2O1SB7O4!%Na5rO3SB8Q<CO!$}T,B8O1SB9Q>zQ<CO1SB:O3SB;!$J1BB8QB9!#_c%B9O2Q<CQB:!s7':O2O<fGO4SB<QB;!$z5/sO3SB=O1SB>!w[$U!tT$!#B}$B?!$z;2JO3SB@O1SBA!sT-!#?n$BBQ8>!$ot$!#97$3SBCQ!'X75!#A8&xO3Q2QfdO3SBD!$F78y!$zZ1SBE!$F7+!'X<&SBF!sa'!s>'O2Q8?Q;!$R^/SBG!$F5+!,5%'BH!$F82cO!$F86!';G&O2Q;w!$?&+SBI!$F;+!'X`'BJ!$?7%<PQ1WQ;y!u;2K!$F#+!'XI'BL!'720!|_$TQ<Q!$?%/SBM!$F,+!';n'BN!$>d+@h!$?-,SBO!$E|+!$,5'BP!$F#5!':x'!s5+!sk,Q!$F&/!sP'SBReSBSQBRQ8VQ3!$|'$SBT!%\Q71BO3SBU!vx0B!,4_'2V!s3,!tE,VQ8Z!s>'SBW!$J224!$FA$SB!'8M%BX!w,2YQ8]!sL,Z!$CD24!-G%$SB[!w1%B[!w12\Q8`!sL,]!$uj:1EO3SB!-81,!sf'_Q8aQ!s?&SB`!%\I:1FO3SB!-5h%Ba!sf,b!w=&!sB&SBceSBdQBcQ8V!';q'Be!w6,<W!v~0!&mO%O2Q<X!vv/fQ8Z!&ml'Bg!vv0=E!vk%=E!vk2hQ8]!&mF'Bi!vk0!&m'$TQ=!$JD0SBjQ8`!&m''Bk!ux,9f!vH0lQ8a!&lv'Bm!vH0!&lv&<>!sV,n!'>n&!&ly%BoeSBpQBo!$Fx/=Q!uB&!'Dm'Bq!$Fc:p+01N!$Ff&Br!yh&r!s_+sQ@2Q=X!$FY'90Q!$xw7!s%+!$E|26!$Dh37!$w}'!,6G/b!$Eq><!$Eh;!%W{'@<!$y1,]!$Ec7!tk3!tb,6O3SBt!$Fl3!$ew'e!%ZG7!tn,!$HH&!sj5!$GJ'7b!tn-e!tn:!$GG,Bu!%Yk=4p!,7S/2!#r]2!,7|-8Q7h!'At0!${S+!s\/\!s\2!$Ge/SBv!%Z5~!#s>$!%XW+_!%Yz0SBw!$GQ~1!%[[0<a!#g~%5cO2SBx!tW0y!$E'CO!#h9Z!$~;O!'V?-Bz!#i__Bx!%Yo0B{!su`!%#5$!+$?+B|!suC!%[0,!sH:!%#Z-!v~V!#k7$!#zP5|!+AP$5EO3SB}!&vl$B~!wMH!sh%B~!&R0'!#xX1O8!$onk!$Jc%Q!#6r:!%[W'3!#;N'f8O2SC0!%[a-SC1!sP2C0!0Gt$!sF'!#]1&5R!0Gz$T!$pk$2!%%p%O2SC!#I&%f8Q1UO3SC4Q!'hv&f9!s9&5!#9_'!-Zp$Wf9!/+c&C6!#Mf-f7!tt%7!#9t$C8!#M`'f7!-[S&!%$4':O!#K4$C9!&vb$C:!#Me'C:!#m6$C!,fn3!s+D!$K|Of0!%7|2iO3SC;!#=>$!#AS1TO3SC<!sA%2VQ!s1/!sW%p+02aQC;!sA$Np!$5:$f<fBfg!$s%$_p!-Oz%2YO?SC!$s6-!$JfC!#Qk224!#hz01MO3SC>O2SC!$_U$SC!+Gd,!sY,=PO!#bY3!0?i%SCA!wP&!%[@+CB!wP&!x]$!$L&~!$L&V!$Kf-[!#U/5ZO1Q?tO2SC!#Gb%CD!v22!sI$<?O2!'li$CE!&{h$C!'JV+C!'JV%CCO!&[g<K!#^L$!xq$1!&[gHHp+01ofmflfkfgff!&{h8E!&{h-AuQAyQAzQA{QA|QA}Q!#Z5+2Q!#V[:2!&{hAB0!sd$4O3Q!#V9;B6!&{h$B7O4Q!#T&$B>QB?QBAQBBQ!#R}4BDQBEQBFQBGQBHQBIQBJQBKQBLQBMQBNQBOQBPQBQQ!#N6$BTQBVQBWQBYQBZQB\QB]QB_QB`QBbQ!#JJ$BeQBfQBgQBhQBiQBjQBkQBlQBmQBnQ!#G\'!#GA$!#FfT!#B},!#AQD!#@MD!#?>D!#={D!#=ND!#<y~!#<yUB}!&~X$CG!#<`MCG!#<`~!#<`IC1QC2QC3Q!#;G$C5Q!#:y'!#:e$C9!&}t$CH!~y,H!#:E~!#:E+Q!#8yU!#8L$CA!u'&I!u',I!#7x~!#7xv!#7[$CE!'$]$CJ!uA,J!#7A~!#7A8!$+j:!&Dm&3!1/D$!&Dm$!&Dg%f[f1f5fSfKfCfAO;p+01K!&i9X1!&i9&!$&B4AhO3QA!+HP'012QQAb!&h2,!$#c$hO!&h20h!s+'!%@8h!#<r&@!&B2&[!s4$rQ@!'Ya+!%rV$CK!x7,K!$X:%l!x7$Q@mfuO6Q?CfYO6!#i-%6fVO2fFO6Q@iQ@j!%-g$GfVfUfTO3O<O!z/%!u9%L!%un/0!%un4!uk$ci3m2_H!sX$!+pm$k!&Gc,!uh%!uq2!s+$d!&oDB!xq%!sLHf!sLHg!sLHh!sLG3l!sL712R!sL$212k!v@$=!s+$!|/$!&nE%l!s+$jQ5ueQ42Q5vQ5wQ1=g038FSCL!zK&CLO!&U'&CLQ1GQ1!1:@&CLO4Q!1:Q-CLO4f1g039jQ!/;m+C!+Sn$3g03;Pp+01R!-o1%!s3$O!s8$!%yX&1Q!%yX-!$l&$P!y}'1N!#rQ$!#rd'!$$1%3f2f1f3g03=N!s\$!s6$nf0!/1BT3O!/-{&S!%Iq$!/'J5S!&j;+f0!&j8,DQ2\Q1DQ6l!#Mt&[Q6kQ1cQ16O1SCMO!/'C6kQ!s?$!$rG$DQ2]Q2`O2SC!%x%%!s$%!wo$!/1BU4!uE+T!uE<T!#PW$!uE,m!uE1>O!uE-mQ!u=:m!u=-!u27g03?ISC!x\$T!xZ&!+wN/!'q'$!+wN'!%k1$SCP!x]/!+jr$CQO3!&g6$!/0o'!/3e$!/35$!wK&!/300!u+:F!u+<!w#J7!w#+W!w#%!//\5W!$BT$[!$3u&>!0bH'2m!ts'U!s<$!u%,>P!u%&!//U2!s?'!yF+nQ!0W:&!u/&!w&%X!w&&W!w&0Xp+01VO2SC!$[F%!y-$2SCS!w,/S!|d&8f7!//P26Q!//$7Z!1-w$[Q!//$2:O3SCT!uf+t!uf,CT!uf/CT!uf&!//-2!s?'!uf+uQ!0U_&!wo1!tY'[!->`$[Q!//52;O3SCU!tY+{!tY-U!tY0U!tY&!//;2!s?'!tY+|Q!0TB&!w?-\!w?&[!w?0\!vD$!{C+X!#4w2W!w9&<f;!-~Y,!/1N'7O1Q!/1A+36!u2,!uU+>O3SC!/2z/CV!t~%!/-~3!s?'!u?'37Q!0Rw&!vp'3<!t1,6!/`V/6Y!s|&!//%3Y!s|2=Q!0QP&!v;+`!v;&_!v;0`p+01!$gn'!-7$$!v;/[!v;&@f?!v;'!$<}$;O!$9A$!v,6BO3SCW!v,0W!u/&!//%2!s?'!u/+DQ!0PE&!sP%!//|-6\!sl&H!uu3\!sl2JQ!0Nv&!us&d!us&c!us0dp+01b!us+`!us3_!us&DfC!/1q,6!/bG/!ul+FO3SCX!tp&P!u^3X!tp2OQ!0M^&!uV-`!sd&V!uV3`!sd2UQ!0LG$!uT&h!uT&g!uT0hp!&5L$!uT&d!#3t$Y!uW/!-no$3!&nk$!$PU'6a!}<&SQ2T!1,v%!t_1!uk+JO3!ti2[Q!0KV$g03ACSCZfE!#c2$!sa$3o!0Jk$!0KF$3g03C1p!/0#'!u1,!s6$j!u1+h!u1%[!u/,g!#:+$\fLfK!$YO$1hO!$YO/!'n@%@=Q!%Vi,\!-Jn31dO3SC]Q2NfuO!%-`%!/1<$d!$?a$\!su&jO1Q6bf1fQfYfifmp+01T!%VdK1!sV$k!uH+i!uH%^!%Vd+C_!%Vd41!#]O%1h!%S>$C`!s902O3SCaO!%S>2!v$$4=O3SCb!s>45!uf$cO2SCdQ87QC`QCaQCbQCc!%RHD1h!sp-!%S>,!wg'e!%S>O!st0Ce!%S>3MO4QCd!xL&i!xL2!v_$Q8>QC]Q2Qfi!%Rf<1e!&-$?!+FV2fz!$-F%!ss'!s8$O!&,P2f|!sM&SCf!#WT0!$2l$f{!sm'!$2f,!s[$!$2c0!sn+O2QCfO!%Qr1!sD+!%Qo4f}!tO+gO2Q1WQCg!u]2]!sM/!&,;4f~!sh+h!ue%ChQ!%Qx4!sM+!%Qu5@!vJ+!%Qu5@!s^4!$2t'!0Zm'!s5+!se,!$2q,!sM'SCieQCiQ8V!&=T&!vt,6x!vp0!$Z=%O2Q2V!s3,!vt/!$Z_&!vp%@WQ1WQ@V!vY4!%Y0%!vU3!&=`%SCj!vQ&j!vQ4!&>'&!vM/@8!vF7!s<'!&$j/]!s:%?]!v12!s?&SCkeQCk!%NJ2A!$0Q%Cl!x{&l!u~'!$-X->m!sD%>!+gf&!+Eyo!%K:,!+CyD!+BZD!+A;,!%D\~!%D\8Q!%AU07!%AU'!&mk'!{j'!&8k'!+A'4!sB,>s!$TJ+QO1O1!sn$!sJ+7D!t3$!#52$2EO1Q7F!+@c%lfnfofpftf|p!+UI&Ip+01o!+@Ta70!%A=2!+@9~!+@9@C[!%&p$Cm!%@K/C\O2SCn!%@K'!#>5&o!%@K%!%=<&FO!#K2,LO3O2SCp!sE$!#_#%f0Q1cQ9JO1SCqO2QC!0N:&[QC^!$Kh41h!$Kh&SCrO2SCsf!%@;2!'aK62N!0cA$!tX'M!tX%tQ!tB0C_QC!'aI-1!$I60LO!'HV0!+mJ$Cu!$h8&J!t',SCv!s3$!#S1:!$hE&1n!'15,HO2SCwO!$hO&C!t;0cO3SCx!/92'!#T/8Cx!s}&m!s}-GO2SCy!$hi?!t7/d!#Tj'n!$hvBIO2SC!/>~+!s='uO2SC{fq!ty1C{QCwO!$hp4fvO2SC|!t-/!s@'KO2SC}!&,6,!#S|0C|QCz!sx7wO2!s0&JO2SC~!$gMGfy!$gJ@fxO2QC!/=T'2GfxfK!tL%2GfyfL!$gA+fzfM!$g>'NQ2G!u7$012N!$^[-1!&P4/!yg%2O2SD0O2SD1!$^[25!$Vr$!$QU&5p!#F4%!sj2c!sj%2O!$^g+6Q6q!s_,6!$^g,!$U]'@i!$^g;!&#2&f!$Yj+8!$XA,`!wc%!$\B7!u604QD1!u7/4p!#Jg%D0!tz-5Q>:!u[-!vH&kQ!uG$!u,'!$do%!$Wd30!$Wd-!$\851mQ@s!+Jc%p!$nu$!uL-7!uL0!x'%Q!$j`2!|F1>F!$r1%8!#a~,!uj-9!#8\$!#]}-6t!#WV$TQ?WQAlO2QAmQ2uQ!1-j-6O!%$Z&!%CR%SD3!0g</D4Q!$k+$7O!$k+&7!%<Y%O2!{v58O2SD5!s3&Z!tN$9\i3n3Hrb!w|$n!s+$Mi3o3RBC!s3$oi3p4RBA!'Mu$pi3q3RB0!s3$qi3r2N!'@d$r!s+$O!s+$Q!s+$Ri3s2rapB013s!vZ?@!/TA5Q!v;%!va$@?!uQ&RO1Q6s!vU'6uQA[O!$n?0TO!$j[+!0q;&!%BR$1!#F\+fV!#G9-!w4,W!w4+!#\]$!0pG1!0VY-!%/X&8!w-9YO2SD6QD6O3fN!tl,Z!tl&g03E1Q9\f6!#Pg%D7i3t3HeqpB213t!vQ$n!s+$!':q$o!s+$p!s+$q!s+$r!s+$!';'$!':}%f~f4fzfvfnfffbf^f]f[f8O!#x;$!#xA32p+01YfWfVfUO9f{!'aWa!#8h4C~!&=f/012QQCz!#wD2C~!#wD03n!s+'013KQ2XQCuO1SD8eQD8Q@v!}s%CxQC^QCrQCvf!$v~%OfC!%RY,CsQ3ofG!x#'!#>7,!xN$!'Y?&C!1O-%!#>_&6c!%LJ,d!%MQ+H!xp+bQ6cO!$tn3!'Yn/OO3O2SD9!#?9$!#V\'o!#<}$!#V\&k!xg%!$=Y+D:!#xa$D!0_&$0!s=,!#A24j!#56'!tm$!%}I%!%G^,!#3|$0!#=S$2SD;!tD&l!tD%<!#CQ$D=Q3ofJ!vD-D<!%GC'!-9=$D>!%GC=AIQD!1aQ$[QD;Q!%F{2!t<$!sk$?QAKO2Q!%Ff^AMQD<QD!%E9&D!-Hl'!s=%!%F1'Q!%E1&J!%E1$J!%E1-!+fK$<f0O4QD>!#W]%mO!#W]0mO!%7T8!%E:2]QAOO!/5+H!$Qm0!%D{-!$Qy1!s2+!,2hH!$32EAQ!%DO$D@Q4}Q9L!%DOgLQ7n!$LM+!srC!&<-,!%DqP7O6SDA!tZA!uN%!$5]3!#Q>]!%8J7!|+$A!0Ma$!#x_$EQ1@f5f!xb$aQ1qf8!}5+f5f6!%6p+f3f4O2SDBO!$5J:!$52B!%DJ2M!#3u-SO3SDCO2!#3u0!&CJ$!}3$D!{>&oO!%D,'!sg$!s;'QDDQDC!s~&f2f7f=!&M8/!%Cx9!%9p-fP!#5J$E!tS%D!-SR%D=QD!-8;$DFe!#9=+Q1TQ3dQD:!,&V&1l!}92l!}9:!%Aa3!&WF8!s605!&WV%!|\b!%AM%Q!|Ng!%O;%0!++i%CMO2!$=d$!%A`r!t,%q!t,+!u4+DA!%Aec!|5<f0!|/$AU!#9L&f2!uY$!06a$q!|Z,!yB$5U!%Am$!{y`6!#@`&20O2SDG!y]&nO1!%A/0!'g;-fRO3SDH!{y%e!sX,QDGQDH!sT&f2f8!$5~$!#mW'!{10!%@g@213c!uh,Cp!#Vc%!$n3%CmQCpO2O2eQCnQCo!$7_&1lfLO2f>O6fxfLfKfJO3O:i3u3LRb!s{$upB013mi3v3Sb!'W#$v!$7-Bi3w3Sb!s3$3w!$5MBi3x2Kb!sR$x!sREy2C!sR%y!$6MGn!sxEz2r!sx%z!$6yBO7i3{2H!sT%{i3|2g!$=0$|!sr$bQ5ve!#K4%!#KH;f1Q2L!$6O&2MO3Q2mg03EPQ62Q62!#w_%R!#w_/Sp+01Q!#CT'OO!#z51!0v$%f3!0cq%3GOg03I5Q6!$\6%QCZf!0J&$!#@T$3of!sg$Nf2!#vu%J]Q61!t:$QCPQCQf4f3!#6-%!,Vj1!&v6%!#vF0D!#vF4LO3SDIQ2Nf]O!#vF&V!s?%2SDJ!s\%!sx%RO1Q6Kf1f9fAfQfUf{!#vFL!&U4$!v:+!-QZ$DK!#vF+DL!#vF=!+wq$SDM!s902O3SDNO!#vF3PO!#vF%DO!s>45dO3SDPO2SDQQ87QDMQDNQDOQDP!#uPEP!sp-!#vF-!$67$DR!#vFP!st/DR!#vF/ftO4QDQ!xI&Q!xI2!%vW$8>QDIQ2QfQ!#vC1C>!#o|1!#v6?!,=c3f!,=`1!#R~$!%$$'DS!#v67!,=i6f!,=f4f!,=c,DS!#v63!,=`<f!%$m'D!,9}%D!,9}4!sM-!#v65!%%$'D!#9}%DU!#v66!,=c9f!%%I'!#v32!s@,!#v00f!,=Z,f!,=W6!sG+SDVeQDV!&Eh11XO3SDW!vu3!sG-YO3SDX!w%0D!,:T'2V!s3,!w,/!s;&!&xv=1ZO3SD!#v0%D!&M3%D!&M34D!&|d@p+01[O3SD!'}0$SD\!w=&\!w=4!sI&!%&2;\O3SD]!wE7!s<'!%&+:]O3SD!%&l%D^!wI2!s?&SD_eQD_!&Ff=!0Ak$!sQ$`!v,&`!w-'!+kv3fp!xE+!&G;%D!&G;&!#w^z!#Ph:9D!/5<=!&D>/!,=s,9Ef6Q9B!&Ce~!&Ce79M!&CM~!&CMHA\!&C@;!#zk~!#zkF1_O!,=$51gO3SD!&MX$!#4W%x!#3}'!#zx0!s?-VQ!sY'!#^;$xO1O1!s:$!sL&6p!0=7%1g!$5f$_!#XX+!sD/o!,<t'TfVfWfXf\fdfhfpp+01W!#{1aCY!#{1~!#{1Q!18r$SDc!#{10!~E$!,<G+!$MF%D!,<G82vQDKO2SDfQ1TQDLQ!1wQ&!#yL0f4!#vs/JO3O3SDg!#r~/KQ!#r:1!&gv$DhO2SDi!#r~11!,:>'D!-hI21!-a[$Dj!#pv+1!-fB/1MO!%N@+1!,:`,1!&2[$!#bh4R!#|t'Dk!#s>8!#E8$!,:|/1Y!#s>U1UQDiO2!#E=1KO2QDh!uF-!-dm/1L!uF/!-,n%1LQ!ux$2!#Fi+!uQ/6M!uE%l!#sB:N!vt3FO2!xD$!tb'!,8|/1X!#sT21!'J5/1NO3SDm!s6$!#~cCYO1O6QD5!#qn%}3Hr!%\x$}i3~3ridpB013~!sp=QDm!sq&X!#p{,!'&Z$!#~THO!#~T'Y!#~TB9O2SDn!#~T3`O2SDof\!#~T0Do!uN%1!#pZ2aO2SDp!t-/!s@';O2SDq!#~T;DpQDn!sx7bO!#~T&:O2SDr!#~THd!#~TAcO2QDq!#~T,cf;!#~T'df<!#~T,ef=!#~T'>!#~T2!s:'!x2=!wU/V!wU+`!#yp71ap+01!+Bu'!0aM/!s@%3SD!#vQ'1[Q!#EZ&!#z00!#y^9D!#pN%!w;-5QCy!wY'13}!s+$M!s+$o!s+$p!s+$qp!#y&9!{#$s!usJU!us+_!{4->!#y1,!uz%`!vH%!uz'?!uz2V!+9w,[QD!'D|%3PO2Q3T!#y>+!+BM$1!#Ij,C!#JD-Q3\!vB&E!vB+EO1QD!#|z9FO2SDtQDtO3fEQ3`QD!#:e$!#xL$}!s+$!#xLNff1fbf^fVfNfJfFfEfCf5O?ff!#x$s!|@$!#x$1Dn!#x$2Dr!#x$1!uI%}f8f3f6!-7d$!#z531Sfyf8f7f6!$s}%KQ2XQDgO1SDueQDu!#xQ%U!xv0KO3QDK!#:<5P!#:<+vf5f4fqf7f3!&LQ0DKQDv!#j5$!&wO$DfO!#xa-LQDl!sE%!/Y7$1TQ2~Q6L!sK+D!#;y-!zU%!#;|/SDwO2SDx!t>'!-g|$Q!$'e$O!#x:/wQDk!t:%!sA$!#wy+CS!#?x%y!};&O!$:z'S!#wX'!&IA$Dz!#wXAyQ!#ZK$CR!#wX4!1_I&D{!#wXgCSQD!+'=&D{!|L+!s=$!#wX47!#wX$7!#wX-!uJ$!#wX&z!#Xr%U!#Xr1UO!#mE5!#mB4!s+$;H!&i|'!#m8&4Q4m!%IT%:[!#m=a!#t=$Bx!#m=f!%E'$!#ve4!#vCP6O6SD|!u+G!'wF1!#LlW!#m+4!zd$5P!#v8$3!xr'f4!#v8$qf!&6n&D!%;?$!,vs1!#l|B!#lv+2Nf:O!$'g&!2q;$!#D[,[p+01YO2SD}!yK&WO!#ue'!s^$!s;'QD}!sr&f2f7O7!uk$!#u`9!0oh&!tB$!&TH%QCS!}S%Dy!sF&!#HC$~!#uX-Dx!{1&T!{12T!{17!-cg84o!#~df7s!#rx/SE0!y~CE0QD|O7!y7p!&x'$!#s:%!v|$5PQDB!#s;$!xuP6T!#5f$!2=S&!vv&VO1Q6SQ3;!s?&f2!-0[/oQ!wf0!#pU,!#r5C2N!&$E$!xr$!&_>%QCP!xr&c!sF&O2O2eQDdQDeO6f_f4f3!+`S$O:i403LR'pB2140!#;^%!,-9$}i412!0WT$4!#rE$~Q5we!&w4&!+t7%?!s+$@!2&x+Kp!&jz&M!$~6'LQ25Q46O1Q5jO3!#Si%!&6y%Mi425ATOPR!tR$!&OQ$!#?[%!%'eF3q!sLHr!sLHN!#sJGO!sLHP!sLHQ!sLHR!sLHs!#t^Bi432SHpB0143i442GR!s2$4!#weC452A!sR%5!sRE62GL!sR$6!sRE72C!}h$47!sRE82WF!sR$8!sR?2!sR$94Hoff!sT$!#EO$!%8q%i4:2Hv!s>$!+TB$Si4;2Hk!s8$;!s~21!w+72q!sLH0!wR21!wR/!sL+1!sLH2!sLCi4<2M!wf%<i4=1!uW%!+x_$Li4>1!v$%!%2=$!#I/$Bi4?2st!s>$?o").
Qed.

Lemma rmrep_meta_set_avail : forall st m g v,
  rmrep st m -> meta_slot st g -> 0 <= v < 2^32 ->
  rmrep (upd_meta g (m_set_avail v) st) (write_to_mem m (wa (conc st g + 24)) (le4 (wz v))).
Proof.
  intros. change 24 with (Z.of_nat 24).
  apply (rmrep_meta_store4 st m g (m_set_avail v) 24%nat v); auto; intros; reflexivity.
Qed.

Lemma rmrep_meta_set_freed : forall st m g v,
  rmrep st m -> meta_slot st g -> 0 <= v < 2^32 ->
  rmrep (upd_meta g (m_set_freed v) st) (write_to_mem m (wa (conc st g + 28)) (le4 (wz v))).
Proof.
  intros. change 28 with (Z.of_nat 28).
  apply (rmrep_meta_store4 st m g (m_set_freed v) 28%nat v); auto; intros; reflexivity.
Qed.


Lemma rmrep_set_active : forall st m sc v,
  rmrep st m -> 0 <= sc < 48 ->
  rmrep (set_active sc v st) (write_to_mem m (wa (RCTX + 80 + 8 * sc)) (le8 (pw st v))).
Proof.
  intros st m sc v MR Hsc. pose proof MR as (WF & (C1 & C2 & C3 & C4 & C5 & C6) & (G1 & G2 & G3 & G4 & G5) & AR & GR & SH).
  assert (Hconc : forall q, conc (set_active sc v st) q = conc st q) by (intros; reflexivity).
  assert (Hpw : forall q, pw (set_active sc v st) q = pw st q) by (intros [q|]; reflexivity).
  assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
  pose proof (length_le8 (pw st v)) as L8.
  unfold RCTX in *.
  split; [|split; [|split; [|split; [|split]]]].
  - exact WF.
  - unfold rmrep_ctx.
    change (rctx_head_cells (set_active sc v st)) with (rctx_head_cells st).
    change (usages (set_active sc v st)) with (usages st).
    change (unmap_seqs (set_active sc v st)) with (unmap_seqs st).
    change (bouncess (set_active sc v st)) with (bouncess st).
    assert (E6 : ctx_tail_cells (set_active sc v st) = ctx_tail_cells st).
    { unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx set_active upd_ctx c_seq c_brk set_active_map]. destruct (c_brk (s_ctx st)); reflexivity. }
    rewrite E6, actives_set_active by lia. unfold RCTX.
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    split; [|split; [|split; [|split; [|split]]]].
    + apply rw_cells_frame; [exact C1|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + replace (602800 + 80 + 8 * sc) with ((602800 + 80) + 8 * sc) by lia. apply u64arr_write; [exact C2| rewrite L1; lia].
    + apply u64arr_frame; [exact C3|lia|rewrite L8; lia|rewrite L8, L2; lia].
    + apply u8arr_frame; [exact C4|lia|rewrite L8; lia|rewrite L8, L3; lia].
    + apply u8arr_frame; [exact C5|lia|rewrite L8; lia|rewrite L8, L4; lia].
    + apply rw_cells_frame; [exact C6|lia|rewrite L8; lia|rewrite L8; cbn; lia].
  - unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *. split; [|split; [|split; [|split]]].
    + apply rw_cells_frame; [exact G1|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G2|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G3|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G4|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G5|lia|rewrite L8; lia|rewrite L8; cbn; lia].
  - intros a ar Ha. cbn in Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & _).
    destruct WF as (_ & WR & _). destruct (WR _ ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rarea_rep_frame; [exact (proj1 MR)|exact Ha|lia|rewrite L8; lia| |exact (AR a ar Ha)].
    rewrite L8, Ca. pose proof (round_up_pg_ge (r_len ra)). cbn. lia.
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & _ & Sb0 & Sb1 & _).
    destruct WF as (_ & WR & _). destruct (WR _ rb Hrb) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rgroup_rep_frame; [lia|rewrite L8; lia| |exact (GR b gh Hb)]. rewrite L8, Cb. cbn. lia.
  - intros rid r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_ext; [reflexivity|].
    destruct WF as (_ & WR & _). destruct (WR _ r' Hr') as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rshadow_rep_frame; [lia|rewrite L8; lia| |exact (SH rid r' Hr' Hk')]. rewrite L8. cbn. lia.
Qed.


Lemma rshadow_rep_le : forall st st' m rid r,
  shadow_le (get_shadow st rid) (get_shadow st' rid) -> rshadow_rep st m rid r -> rshadow_rep st' m rid r.
Proof. intros st st' m rid r [_ HL] [HW HB]. split; [exact HW|]. intros o v Ho Hc. apply HB; auto. Qed.

(* [comment removed for export] *)
Lemma rmrep_upd_shadow : forall st m rid f,
  rmrep st m -> ticks_ok st ->
  (shadow_le (get_shadow st rid) (f (get_shadow st rid)) /\ sh_ticks (f (get_shadow st rid)) (s_tick st)) ->
  rmrep (upd_shadow rid f st) m /\ ticks_ok (upd_shadow rid f st).
Proof.
  intros st m rid f MR TK [HL HT]. pose proof MR as (WF & CX & GL & AR & GR & SH).
  assert (Hconc : forall q, conc (upd_shadow rid f st) q = conc st q) by (intros; reflexivity).
  assert (GS : forall rid', get_shadow (upd_shadow rid f st) rid' = if N.eqb rid' rid then f (get_shadow st rid) else get_shadow st rid').
  { intros rid'. rewrite (get_shadow_unfold (upd_shadow rid f st)). unfold upd_shadow, set_shadow. cbn [s_shadow].
    destruct (N.eqb_spec rid' rid); [subst; rewrite lookup_insert_eq; reflexivity| rewrite lookup_insert_ne by congruence; reflexivity]. }
  split.
  - split; [exact WF|]. split; [eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX]|]. split; [exact GL|].
    split; [intros a ar Ha; eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)]|].
    split; [intros b gh Hb; eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)]|].
    intros rid' r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_le; [|exact (SH rid' r' Hr' Hk')].
    rewrite GS. destruct (N.eqb_spec rid' rid); [subst; exact HL| apply shadow_le_refl].
  - destruct TK as [T1 T2]. destruct HT as [HT1 HT2]. split.
    + intros rid' sh u hl ch Hs Hu Hin. cbn [s_tick upd_shadow set_shadow] in *.
      pose proof (GS rid') as G. rewrite (get_shadow_unfold (upd_shadow rid f st)) in G. cbn [s_shadow upd_shadow set_shadow] in G. rewrite Hs in G. cbn in G.
      destruct (N.eqb_spec rid' rid); [subst sh; eapply HT1; eauto|].
      unfold get_shadow in G. destruct (s_shadow st !! rid') eqn:E; cbn in G; [subst; eapply T1; eauto| subst; rewrite lookup_empty in Hu; discriminate].
    + intros rid' sh pg t Hs Hp. cbn [s_tick upd_shadow set_shadow] in *.
      pose proof (GS rid') as G. rewrite (get_shadow_unfold (upd_shadow rid f st)) in G. cbn [s_shadow upd_shadow set_shadow] in G. rewrite Hs in G. cbn in G.
      destruct (N.eqb_spec rid' rid); [subst sh; eapply HT2; eauto|].
      unfold get_shadow in G. destruct (s_shadow st !! rid') eqn:E; cbn in G; [subst; eapply T2; eauto| subst; rewrite lookup_empty in Hp; discriminate].
Qed.

Lemma rmrep_havoc : forall st m p n, rmrep st m -> ticks_ok st -> rmrep (havoc p n st) m /\ ticks_ok (havoc p n st).
Proof.
  intros st m p n MR TK. unfold havoc. destruct (n <=? 0); [auto|].
  apply rmrep_upd_shadow; [exact MR|exact TK|].
  pose proof (sh_ticks_of_ticks_ok st (fst p) TK) as T0.
  set (sh := get_shadow st (fst p)) in *. destruct sh as [cells hav havp]. cbn [r_cells r_hav r_havp].
  destruct ((snd p + 4095) / 4096 <? (snd p + n) / 4096).
  - destruct (havoc_pages_le cells hav havp ((snd p + 4095) / 4096) ((snd p + n) / 4096) (s_tick st) T0) as [L1 T1].
    set (hav1 := if snd p <? (snd p + 4095) / 4096 * 4096 then havoc_units (snd p) ((snd p + 4095) / 4096 * 4096) (s_tick st) hav else hav).
    assert (S1 : shadow_le (mkShadow cells hav havp) (mkShadow cells hav1 havp) /\ sh_ticks (mkShadow cells hav1 havp) (s_tick st)).
    { subst hav1. destruct (snd p <? _); [apply havoc_units_le; exact T0| split; [apply shadow_le_refl|exact T0]]. }
    destruct S1 as [L2 T2].
    set (hav2 := if (snd p + n) / 4096 * 4096 <? snd p + n then havoc_units ((snd p + n) / 4096 * 4096) (snd p + n) (s_tick st) hav1 else hav1).
    assert (S2 : shadow_le (mkShadow cells hav1 havp) (mkShadow cells hav2 havp) /\ sh_ticks (mkShadow cells hav2 havp) (s_tick st)).
    { subst hav2. destruct (_ <? snd p + n); [apply havoc_units_le; exact T2| split; [apply shadow_le_refl|exact T2]]. }
    destruct S2 as [L3 T3].
    destruct (havoc_pages_le cells hav2 havp ((snd p + 4095) / 4096) ((snd p + n) / 4096) (s_tick st) T3) as [L4 T4].
    split; [|exact T4]. eapply shadow_le_trans; [exact L2|]. eapply shadow_le_trans; [exact L3|exact L4].
  - apply havoc_units_le. exact T0.
Qed.

Lemma rmrep_hdr_havoc : forall st m b, rmrep st m -> ticks_ok st -> rmrep (hdr_havoc b st) m /\ ticks_ok (hdr_havoc b st).
Proof.
  intros st m b MR TK. unfold hdr_havoc.
  apply rmrep_upd_shadow; [exact MR|exact TK|].
  pose proof (sh_ticks_of_ticks_ok st (fst b) TK) as T0.
  set (sh := get_shadow st (fst b)) in *. destruct sh as [cells hav havp]. cbn [r_cells r_hav r_havp].
  apply hav_unit_step. exact T0.
Qed.


(* [comment removed for export] *)

Lemma rmrep_transport_high : forall st m m' W,
  rmrep st m -> munch W m m' -> wmono psegs m m' -> W_high W -> rmrep st m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#&x5p%1p%2p%3p%4p%5p%6p'2p'3g0000g001VS10g0029S11g002WS12Q!s%1g003<S13O1O1S14O1S15O1S16O1S17O1S18!sA%9g003aS1:Q10Q11Q!sM%;O1S1<O1pB1000S1=Q1=g00YNS1>g03L^O1g008FS1?f3f2O2g00=eS1@g00dOS1Af4O1Q!s5$fJS1Bf4f3O2!s7%hCS1Cf3!sF'j@S1D!sF/l;S1E!s7%g00n7S1F!s4%!s$'g03N=S1Gf2!s>$3g03O^S1Hg02<\S1If5f4!s<$Q?S1Jp,2rcf4O2Q1?f8f6O2!uK%!s+/f0Q1Af6!ta$Q1Bf7f6!t\$Q1C!s<+D!s<-E!s2'F!s/%!s$'!se&8f7!se+7!se+!s<,E!s2'F!s/%!sc'Gf6!s7$3Q1HQ1If9f8O3Q!u9'8!u9%<f:!u9;Bf:f9!tH+:!tH+;f:!tH+!s2&F!s/%!u,-Cf;!sW+<f;!sW+!s2&F!s/%!tw':!s5$!tw'=f<!tw-<!tw%@f>!tw;Cf=!t:+?f>!t:+!s2&F!s/%!ti+Df@f?!sK+!s2&F!s/%!t]%>!s3$!t]'Af@!t]-@!t]%DfB!t];DfBfA!t-+CfB!t-%!s/$!s=+DfC!s=%!s/&GfB!s1$!tC'EfD!tC-D!tC%HfF!tC;EfFfE!sx%GfF!sx%E!s1$!sx'HfG!sx-GO2fDQ1AfK!|H&3RhS1KfL!|W'?`S1Lg011mS1Mg00>@S1NQ1:Q1M!}d$>ZS1OQ1LQ!sD%nS1PQ1Lg00@>S1Qg00AQS1RQ1MO4S1Sg00BMS1T!sW$QQ!s?+Uf1g0140S1VfNO1O6g00DKS1WQ1Mf0O2S1XO3!t_%EgS1Yg00EIS1Zg015WS1[f1O1O2S1\!vu$Ng007hS1]g01:dS1^Q!sH%g00MmS1_Q!#5/3Q!#4g&`O1!s$'S1aO2Q1ZO3S1b!tJ%DmS1cQ!tE$9AS1d!tE%!tB$cg00IIS1e!t:+17XS1fQ!sL&1S1gO2g01@KS1h!wC$!u%%i!t~$1]`S1jg03T`S1kg03VIS1l!sr&Q1gO3g01^@S1mO!#4b'S1n!xg%i201rpB1120i213rid!s3$!{r%LQ1M!s+'!x#+Q!wz'Q1SQ1Uf3Q1VfPO1O6Q!w:%!t,$oO3!sZ>2Q1VfQ!sZ-!uE$p!tx$;DS1q!sb$Lf5f3O3!wC$[RQ1cQ!vA%5O1Q!v<%5!v<%rO2S1sg01F9S1tf3!vx%!sU'3!sU+!#9s%uO2Q1t!sc$2!{s'S1v!{v/i222r2!v%$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!xV$2jV!u`$]O2S1wg00<AS1x!v%'x!v%&wQ1xQ1Pg004CS1yg00?B!{>']g00@WS1zO4S1{g00A0!{Y-]Q1zg00AoO6S1|Q1xO4S1}Q1TQ1yQ1{Q!s:+~f1g00BfS20!{}%!w0$x!{x$21O3g00;gS22!w[$M!{b%!wu:g013SS23!uO%f3O3S24!xd-XO3S!uu$Q!{H'7;S26!sU/7O2S28!sI'eQ27Q!|1%!w^$0!w^$2!#8x&N!u]$^!sK,Z!}w$Q!y,$g01;]S2:g01=BS2;f0!|?$>fS2<O3S2=O1S2>!t5$tf0O1!xs&0O1Q2!#:x'!{i$2?O2pB0120!xs'i262a!{t%6i271a!s1$7Q1wg038FS2!vC'2@!x7+2@Q1P!wC,2@O4S2A!wW0!s:%Bf1g039jS2C!wW,2@!wW%DO3Q!wR/!vm%2=!s+$!vV2_Q16O1S2EO2Q!vR%!vO-!s<$1Z!~H'S2F!u[582gh!uP$8i291b!s1$9!#:|&?fMfKO2f0Q1KfNO!~g/!~,<1!~,-XO3Q!#3c&!#3^$!#3WWS!st%!#3MET!sP%pO3Q!}z1!}t%!}l%!}f%!}^+!}8'!}L7}Q1~f1Q20!uH&21!wb2!t^<Q!{|%S!{|-GQ!y|5!yv%!yq+Q!yl:2AQ2Bf1Q2C!tW'!y;4GQ!xM5!xG%!xB1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-H!x0hR!x0:H!x0FQ1?fQfO!}J%!x6GT!x6pW!x6LX!x6|U!x6YW!x6-I!x6hU!x6:I!x6H!w>PX!w>LY!w>|V!w>YX!w>-J!w>hV!w>:J!w>DQ1?fUfS!|L/!wDGZ!wDL[!wD|Y!wDY[!wD-K!wDhY!wD:K!wDF!ubJZ!ubY\!ub-L!ubhZ!ub:L!ubBQ1?fYfW!y~%!uhG\!uhY^!uh+!ueh]!ue9!tTC_!tT-!v5B]!s%$cQ1ef1f0O2Q!#Qy-2Mg03XE!#VO$\f2f1fDf0O6pB0000i2:1n!t&$:!s+$7!st&!s\$Z7!sW%O3!tD-:!ur%g01An!t4&!uE$cQ!#Ti8!s%Tg01CYS2NQ!s%812Q!sA;!sS6!#QE$2O!s,%P!s,%Q!#VD+!#VJ%2R!s93!s$US2S!w>/!v/$!s5'!v9k!ue@!u:fO2S2TO2!xr$>g00NKS2UO1g02;9S2VQ1If_!yy$4S2W!z0&2g00bRS2Xg02[LS2Y!#YG$!zD3Zg03[`!sh%af`f3!zH$IfHf5f3Q2XQ2Yf2O1O1f0O3O:i2;2HB!zQ$;i2<2RC!s2$<i2=2cs!s2$=i2>1A!s1$>!u$%Q2UO1Q2WQ2ZQ!t|%!t6$O4!#9&3=!s+$>g01KTS2[Q1Af_!{-&Bf_f]O2S2!#]D$!}v$!s0$D!s?']!s5$E!s5'^Q1F!s2'_O2S2`O2S2aO2S2bO2fXQ2[Q2\Q2bQ1@!te&^g03]NS2cg03_BS2d!~L$4!#`q$aAS2e!sL$Q1eQ2!|f4!{k%!{A'f!x$%S2g!s,%hO2S2ig03baS2j!s~+Q!syF2OO1S2k!y#/S2lO2S2mg03dKS2n!tv/f4S2o!s{E!s++!u#&pO1S2q!t3/O1S2rO2S2sg03gSS2t!u,-!t0B2NQ!ss5uO2S2vg03i@S2w!ss&!w@&!tz@k!sp3xO2S2yg03jkS2z!sp%!#X+&Q1Bf`f^O2fT!z+'Q2cQ2dfa!w;1aQ2iQ2jfb!s=4mQ2n!s=-o!s=&sQ2t!s=6vQ2w!s=&!t>%aQ2yQ2z!s:%!te,!t/'b!tF&c!tF1b!tF&c!t/1b!tF&!s=5!tF$c!tF-b!tF&c!tF,Q1BfdfbO2f0!t5&d!tL&e!tL1e!tL&f!t51e!tL&!s=5!tL$f!tL-e!tL&f!tL/!t,'f!t,&g!sn1f!t,&!s=5!t,$g!t,-f!t,&g!t,'Q1Bfhff!uQ-h!t3&i!st1i!t3&j!s=4!t3$j!t3-i!t3&j!t3,!sU'j!sl&k!sl1j!sl&k!sl-j!sl&!s:$!tw%lfj!tw%!s[$l!sr&m!sr1m!sr&n!sr-m!sr&n!sr'!sS'n!sS&o!sS-n!sS&!s:%1Bfpfn!tE-p!sY&q!sY-q!sY&r!s:%[!s=,!|A$s!tp+e!s=&!yS$!s=$S2{!s@0!wB$!s@&|!tw,q!uc&!s@&}!s@0!t^$!s@&~!ta2!s=%30O2S31O2S32O2S33O2fD!tl,fAp-0Q1]g01Q7S34g01LOS35O1Q1>Q35O1g01R5S36Q1]f!sm$7g01S1S38Q1]!sE$SOS39g01T3S3:!s;'T^S3;g01U=S3<Q3<g01U]S3=g01Z^S3>Q!sQ&Q3;Q!sG$Q!sB$V=S3?!sB;aS3@!tz%Z;S3AQ1]Q2SO2g01WoS3Bg01WLS3CQ1]Q13O2S3DO4g01Y9S3EO7g02LCS3F!t+7f3O6O7S3Gg01YYS3HQ3<O1Q!tY9Q!tT'XVS3IQ1]Q!tZ%!#7m7!#9$1!s>/!s;&4O1S3J!#7I0O1S3K!s/'L!s>1MO2S3N!tB&2hO2O3S3OQ3BQ3DO4Q3EO7O8g01\L!u3,=O2S3Pg01\nf0f2g01H?Q1jQ1mO!#g+$jg01^`f0f!}k$mO3dg01_L!uM$Zf1O3O4S3Qi2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1pB012Bi2C4__p!s4%C!z5%Q!#H1$2Sf0O2!yu%!#qe&3M!uS$S3Sf1!#J>/B!s+$Cf0Q2T!#Bk+fFO3S3Ti2D7__arith!tR$D!st-XQ2Y!}K'!vh$U!#CT0e!#jI&cQ!sA4!~;&{Q33g03l\S3!|z$pfr!~3/f=fZfYfFQ2ig00KLS3W!y+$5O1S3XQ2Xg01K4S3YQ19!~f'2O!um$Zg01GaS3[g007IS3\Q3YQ3\g03nFS3]g00\KS3^g00[lS3_Q!s%~!s%V^!vo%`O1S3aO1S3b!{41!s$MS3c!s95d!s95eO2S3fO2S3gQ3\!x$'iQ3WQ!w0$f0!vv%h!x71!#Oz$S3iQ3[Q3\Q3eQ3i!zJ&34Q!#5O-Q37Q!#5;%Q39!~g9GQ!#31FQ!#3+%Og01[iS3j!#3:+3XO2S3k!#3H52pO1S3lO1S3m!ui%n!~I%oO3!~K2Q3PQ3Q!}K%!}?%!}6%!}-%!|~0!|m,S!vI&3nO2S3p!}5%!|u5Q3T!|W1!s^'2XQ3e!w&%q!|V:iQ!sA53gg03nbS3r!wB$^O2S3sO6Q!{z$g03oAS3t!x@$9!{e$1m]S3uftg03o]ft!xH+O2i2E1i!uS$ES3vQ3fO4O2g041AS3w!sh'!s>&6!ta-Z!~933O:!~;$|Q32Q!~60!#=%&f9!~6'm!ut-!}|%n!}|/x!ym'!zS/mQ!zD;y!zD-y!zD~!zD0!s+%!#97'lO2O3Q!ylj!#6h%lO2S3zQ!ylNzQ!y\<m!y\8Q!yL,Q!yG00T_S3{g041`!yE/1!y@'|!y@&Q!y;,|!y;2mQ3x!y;;}Q31g043CS3}!y@-!#C%&f5!y@'s!y:'<!#CD&2O1S3~!xa'Y!s+$]Q3^Q3cO2S40O2S41!yN-s!u4+!yR642!so'cQ42!yR~!yR?r!yR%!#4j'7O1S43O2S44!yeorO2S45Q43!yeK45!wC$cO1S46!ym:sQ!sA541Q3rQ3c!#4F$47!yx&<!yx'<!yx$44lS48g046Q!yx749Q40!yx/<Q!s9'!yx+sQ3~!yx;~Q30Q!ys0!#I\&f1!ys'v!ys-w!ys+4:!y&&!y]0v!y]@;!y]-;!y]~!y]?u!y]$!yJquO2S4<!yJO<Q!yB<v!yB9!y79Q!y2$88!y28=!y25=!y22vQ4:!y26fD!#O>+f0!wp~!wp?x!~O-2EO2S4>!w{oxO2S4?!t$$!w{J?!#IM&z!#IM'4@!x4:yQ!sA4O4!s$,Q1BfsfqO2ei2F2C6!tx$Fi2G2C5!s2$G!#nE$n20010!s#$12!s/&i2H1H!sK$Hi2I2C4!s2$I!sW+1!sW3!sR'J2C3!s2$J!sREK2C!}m%K!sREL2C!z2%L!sR=Q2[!#g/&2aQ1!#fD,49]S4Ag01KoS4BQ2Ug00S=S4CQ3{Q1ZO1O1Q34Q2UO1O3S4D!#X2%!se+;SS4EQ!s`&4=NS4FQ48!s`6G!s`3?0S4H!s`'20fS4I!tB$a!s`3J!s`3@\S4K!s`%Q!s[$g04BTS4L!s`3M!#dd,4L!sX+g04DN!y0'!sW0N!#_v+Cf^O1fP!sf&`Q4AQ!ut1aQ4EQ!uM1aQ4HQ!t~1aQ4KQ!tW-a!tW$N!#a-/!s?$b!su5b!su5b!su2b!su/Q1CfbO1f0!sC&d!sy5e!sy5e!sy2e!sy1!sM'f!s`5f!s`2f!s`,Q1Cff!tY-h!sd5i!sd2i!sd/!sK'j!sK2j!sK'Q1Cfj!t/-l!sO2m!sO'S4O!#`;+m!x55m!vC'S4P!s<0!t~%S4Q!s<0!t3%S4RQ4OO2S4SO2S4TO2f@!t%%f=!#7V~!#7V-!#PU4NQ12Q!#\214UO2!sR-4O1S4V!#8%$!#7qc4UQ4V!#7f:!#ZS2BO3S4W!#7y0U!#7y%4D!tz%X!#7u84AQ!sA4!#ZD$4PQ4Tf@!x1%f9!wA~!wA8!#a--!#`z-3KO1S4YO1S4ZO!#Wt04[!wV03O1O2S4\!wVi[!sz,!#<C9!wH3[!wH'G!tl%]!wH:EQ!sA4!wH&QQ4Sf@!|=%f5!{c~!{cG!wK%4YO!#\324^O2Q3k!w,i^Q3X!w$L^!w$'J!tW%_!w$:HQ!sA4!w$&RQ4Of@!#4%$f1!w$~!w$A!#iF1!s8/2NQ16!w:3!wF1`!wFn`!wFO`!wF'M!tW%a!wF:KQ!sA4O4f@!#9=$!#HT~!#HT0!{?7!w:%!#3Q4b!vrnb!vrOb!vr'N!tW%c!vr:LQ!sA4!#HS+i2M2G!#H=$Mi2N2G!#Gp$N!#HI<!#Fp&O2G!#Gp$O!sREP2G!#Gp$P!#GpDQ2G!#Gp$Q!#Gp@2]Q2`Q1y!$<o5y!$<o1a!$<o'fOf2!s}$3!#DK,g00a0S4dfbf2O2S4e!#FT02>C!#E}'O1S4f!sE-ufbg02?hS4g!$fe$O1!sD'C!sc%ALS4h!$4:%1Q4DO3!s$$4Q1!z/$!$:Q%Z!$;v$Yf0g00FCO!tV$i!to&!x5$1eQ4dfdf4O2S4jg00IfS4kO2Q3Wg00Kif1O2S4lO2g00QPS4mfdg02C2S4nfdg00GgS4of4!sn$kQ4lO2S4p!#F}$!$4G&i2R1k!z'$R!v9'!sU$e!#40212Q!$:\0S4qO2!#Jd'D\Q3cg02F>Q3!z-$!#IS-r!#FQ2bQ4dfcf3O2S4s!v['!w&1cQ4gf2!v}5Q4h!$7S$!vx7!v]+d!v],ef5O2S4tQ!vX$4lO2Q4mfeQ4nfeQ4of5Q!v23!v,0b!sm$sQ!ud%!u@$g027;S4ufdfbf4f3O4!#Io-t!uF9eQ4gf4!uF94!uFDg!uF,hf8O2!uC1hQ4nfhQ4of8!uCA!sj'ff6O2S4v!uL/!tA3h!tA,if9O2S4w!tD1iQ4nfiQ4of9!tDAf!sm&gf7O2S4x!tD,Q4ufhfff8f7!vc$!tN/j!tN,kf;O2S4y!tN1kQ4nfkQ4of;!tNAi!sm&jf:O2!tK,g0103fkf;f:fdf9O5!$GJJ!$jI&<O3Q1Vfl!$Kl+4z!sa']Q4dflf<O2S4{Q!$ht,6!sc,S4|O2O3S4}!~q+Q4|O2S4~!s7'eQ4|!$jE$!$j^3!s?'!$j^&2>!sE$YQ1Z!t;&O2S50!sZ0!tS&!s^-c!tj/9!#9%0S51!vt%S5!v{%!s$$pB!$J+$!vLS=!vL%m!vL,53!vL0mf=O2S54!vL7=O3S55!vL$56!vL,55O2S57!vL,55!vL:!s?'!ul$!uE5Q4ufmfkf=f<!zG%!uLK?!uL%o!uL-8!uL0o!$~}$!uI5?O3S59!uI%:!uI-9O2S5;!uI-9!uI;9!uI:!u1J@!u1%p!$X0'S5<!u10p!%$Z$!$zW&!u1,@O3S5=!u1%>!u1-!x-$?!u1-=!tp&g!u13=!$rZ5Q2:Q2;!t8%<O3S5@O!$F|$!$G4$bQ1i!uZ,!u^$4ufqfofAf@!w{%!ujEB!uj%r!uj%WQ1Mf3!u>%A!uq0s!%&S$!uq$4!uq/CO3S5B!sY%C!uq-BO2S5D!uq-B!$uY-4O1O1S5E!u}3B!u}=4!u}+F!u}&!~8'4!}R%G!sq0!tv&!~864O1Q!tH%!~8/H!vi2!us/t!%+}$!$||'!us+DO3S5I!us%J!us-IO2S5K!us-I!tW&r!ug3I!ug=5!ug+L!ug25!u%%M!ug35!ug4s!u[1N!yD3ufsfEfD!yD+!ue$v!%/5$!ue$7!ue/FO!y2&O!ub,!sC+GO3S5PO2S5Q!uo-P!xd/!%+h$5R!u{3P!u{=8!u{+S!u{28!uI%T!u{38!u{/S5U!xg,8O1Q!tK%!v2/V!xe4!uN1HO3S5WO2S5X!uN-W!uN/9!uN%Y!uN3W!uN=9!uN+Z!uN29!te%[!uN39!{499O1Q!tH%!uK/\!xU1yfwfIfH!xU%!uU1JO3!um,e!s>,KO3S5]!u\/<!u\%^!u\3]!u\=<!u\&!uY2<!ts%_!uY3<!x%1`!u\,<O1Q!tH%!u\/a!x#5!u8-LO3S5b!u8/=!u8%c!u83b!u8==!u89=!tO%d!u83=!wk9=O1Q5!#Q61S5e!wi/}f{fMfL!wi+!u?-NO3S5f!u?/?!u?%!#9<2!sX+OO3S5h!uL=@!uL9@!tf%i!uL3@!uL9!s=$!t^$@!t^%j!uX3k!we0!tu4PO3S5l!tu=A!tu9A!t'%m!tu3A!tu9A!tu+A!tu%n!tu3o!wM+p+01Bp+01@fQfP!#5m,!u,/RO3S5p!u,=D!u,9D!t;%q!u,3D!u,9D!u,+!#ha$5r!u,3s!vz-!tM-E!tM9E!s[%t!tM3E!tM9E!tM+EO1O!$ay25u!vO-Fp+01DfUfT!vO%!tZ-G!tZ9H!sk%v!tZ3H!tZ9H!tZ+H!v%%w!t]3x!v#+!t1'I!s?%y!t13I!t19I!t1+I!ue7z!uc+Jp+01HfYfX!uc%!t>'K!sO%{!t>3L!t>9L!t>+L!t>7|O2!so3M!so9M!so+M!so5!u&&Np+01Lf]f\!{811[fO!s|9P!s|+P!s|6!#ts&p+01OQ4dp+01Qf`O2S5}!#UC7!sG$Q4gf_O!#UF7_O!#UF0S5~!#UI3!sj%1!#Ra%p+01SfbO!#UO,S60Q4m!s?$Q4n!s-&ofb!#Rj%S61O2S6!#Rp1S63!uB/1eQ5}Q4qO2S64Q4rO4S65O2faQ5}Q5~fZ!vX$!s%-4BQ35g01M;S66g01MgS67!$So$NPS68Q1]Q3aO2Q!s<$Q!s7&`!s73!$KT%2!s6'^O2!u~$69O3S6:g01PKS6;!#\4$35O1O3S6<!$X<,QWS6=!sw$!s+$!$XH$4O2S6>f2g01RSS6?Q1]O1O4f1!sL05O2S6@f3Q!sG+S6AO4S6B!#gwC!#glECQ1]Q!$hA&2S6C!s9'fO2S6D!#gY%!$XM$2!sL+E!#gi%S6F!#i&+!tSb1!v,$G!#iO&aO2S6H!tN%6!#i%&S6I!t>aDg02K\S6J!tI&6CQ6GO3!t,+K!#kIOD!#kL+3mO1S6LO2O3S6M!u'$!vC'O8O8!#k2Bi2S4__x!#U4$Si2T4__x!#i1$Ti2U4__x!#ik$Ui2V4__x!#j,$VQ!{V21cQ1ef2f4!$XH%6N!s9&4!vp$!yc%O!#3i$f2!s?$f!#WM$6P!sP&3Q6LO!sh$!}?+!s+/!#lZ&S!s+$T!s+$U!s+$Vf0!#4C%RO1O1S6Q!#=&+aO3Q1[fRO1!#4X+!#3,%RfaO2f1fBfJO8S6R!#mW/5}!#mW%5~!#5?4!#uM%63Q65Q1]Q4ifcQ60Q62fX!#k^$!#n{%!~s7Q66Q!~i'O9!s-&b!x<&2gO1S6S!~O,bO2O3Q6:O3Q!~E1!#r>'!~=/6>f2!}t&6O2!~0%AO4!}fD!$cG7Q!$b<98O6!zcA6Eg01[BS6T!$#n/!#s0$3lO!#j6&6UO2!zi'7!~,f6G!#3J&pO2S6V!}z&C!t2&!t0gDQ!~y+V!s}hDQ!~q,GQ6D!~q+!$@gT6MQ!$Z'-6SO2S6WQ6EO3O3Q6W!v,2!~|%!#w2GS!~n%!~f%!~^%i2W4__x!$?>$W!s+$C!{[91@f6Q1Yf1Q!x^$!%VP%f4f6O2!%gC$!s6$6!#3-$7O!%NG%f3!s<$f7!{g$!#?g%e!#3X$6LO2Q3WQ6Sf5!sy$6SO2!%g$8!#3EF!s+$W!s+$C!#Rg&f2O2S6X!#3^%TO!#`e/c!#3[$T!#3[-f2!#3]%TfcO2f1f3fDfLO;!#3\/60Q2XQ3d!#3W3!sF02Y!#AZ2Sg01oBQ61!#A]0!sE-22H!sE@3l!sE4!#w&$0Wi!s@%1!s@4VD!s@4!#xC%5O!s@,!#tm'!s$-1!uWD62!#6U7i2X2Hk!ye$X!s+$RfaQ64Q4rfU!yo3!#@v+Q!#?yD!#>nD!#=xD!#=;Q!#=A04q!$O~/!#=;O!};;!v04NQ6OQ!#<?&!#<B$!#q|$3!#<GXQ!#;\164!z^'r!x,8!$%k$Y3RB!%2%$Yi2Z4RBAL!s4$Z!$%BD[3RB!s3%[!sSE\2NK!s2$\!sRE]3Sa!tT%]!$&DD^3Sa!$&E$^!sSE_3Sa!s3%_!sSE`2Ca!s2$`!sREa3Hr!sS%a!sSEb2!sR&b!sR%i2c1x!sW112c000i2d1e!xC$di2e2A!#Cr$ei2f2A!#D4$f!t<Eg2A!v>%g!sR?2120i2h2H!th%h!s+$!#9$$7Q2]eQ2[Q2^Q2_Q1y!%BB5y!%BB1a!%BB'fK!$-#'22Q1<!s%$!$%i,s!$%W0g04F0S6Y!$%\2Ff0!#4n-S6Z!$#8$NQ1]g04GTS6[g04H2S6\Q1;!$,\$_Q2PO1S6]O2S6^g04H\S6_!t%$3O2i2i2w8!uY$i!#xH%!tl1cQ4j!tl0dQ6Y!%k1$O1Q!tP/Q6^Q6_!sA$3!#v|%ig03?IS6`!$&//!t,/eQ4v!t,0fQ6Y!%ki%!t,85!t,%Q!$L`-x!sh0gQ6Yf6!vX3!#8H2!s|+[Q!vK%1O2Q6]O2Q6_!sd$3Q6`!$$Q/!$%s&4w!t=0iQ6Y!#l2$!t=/3!t=C4!t=-9O1O3g01JZ!wD3jQ4{!t<0lQ6Yf;!v==;!wD/f5!$M}+iQ4y!sp0kQ6Yf:!u-35!u-C5!u--:!u-%3=N!$&K;!$%n$!$%>$!%iM$!$%91!%iE,!#[m,!s?'!#bt&50Q51O2S6!#jH,!$$?9!$#b$!$#2$!t@%!$#,1!t@9!s?'!t@$!t57!vf&kQ54!vf0mQ6Y!#lw$!vf/7!vf3!$#a'!$#+$!#~W$!tn&!#~R0!tn:9!tn<!sj$!yK$!#}J$5@!s+$!#}E0!sc%!#}E5!w-01\!#|z1!ul&oQ4dfqfAO2!ur0qQ6Y!#k3$!ur/;!ur6!#|t$!#|G$5F!s+$!#|B0!tU$!#|66!xv1GQ!#{#0!s;$J!s+$L!s+$!#zK0!sc%!#zK5!s|1MQ!#yH-!uj&sQ4dfufE!uj2uQ6Y!#iy$!uj/?!uj7O!t'$S!s+$!#yB0!ud%!#y65!tf1TQ!#w|-!s9$Z!s+$!#wh0!st%!#w\5!st1[Q!#vM+!uZ&wQ4dfyfI!uZ2yQ6Y!#iR$!uZ/C!{:7!#j?&;!#j?%!tg'ZQ5]!t_&!tu%!$i%$Q!#vu6!tu1_Q!#uf+!st-b!st0b!st&!#uY5!st1dQ!#tM&!ui&{Q4df}fM!ui2}Q6YfL!ui3G!ui7!t^%f!t^0h!t^&j!t^3h!t^2iQ!#sS&!sd-l!sd&n!sd3l!sd2mQ!#rB$!#fi+@!#O+%BfQ!uH1!s;$Q6YfP!uK3K!uK:eQ5p!t>&fQ1dfC!#XC$b!tc2!#Pd'SO3!tm2qQ!#r&$!sV9T!sV4tQ5u!uC/D!uC&FfU!uC5FQ6YfT!uC3O!zS9!tI2V!tI4vQ5x!tw%5yQ5z!tR,H!tR&JfY!tR5JQ6YfX!tR3S!~[7{Q5|f]!ss&Mf\O2S6c!sv3MQ6Yf[!sv3V!sv1S6df!&+1$!#P[9!#_7-!#iq$f2Q6>O4S6e!#jB13O2S6ff5Q6@O4!#_OE!#\QG!#][%OO2S6g!#P=1!#][fVQ!$u?&6g!#][sDQ6V!#][X!#iK-JO1S6h!$fC&!#S3z!}\$f4!{1$!#Bh$!#hZ,h!#hZaN!#[z0]!#[z$N!#hW5Nf]O2f1f:fFO8!#Sv0c!#X}&d!#Sv7!uP$Y!s+$!#ScC!s+$!#S\Ej3Sb!#S0$j!sSEk3Sb!#Op$k!#PDDl3Sb!s3%l!sSEm2Cb!s2$m!sREn3Hr!sS%n!sSEo2!sR&o!sR7!#S'$!#R~$f0!#Wv$p3H!#O:%pi2q1R!s1$q!w6Hi!t2B0i2r2H!t^%r!s+$!t7%9Q2^e!yP$!&$5Ca!%mZ+5@fK!%eK%0O4Q1@g04JFS6i!#Rv$1[f2!#}V'!#_f$4!{v'!#>V%!#qr$j!#f-$5E!#9s$Ng04KeS6kg04MLS6lg03I5S6m!$R=$!&OM$4O3S6nf1O1O3!tH%PZS6o!$QM'1[f6O1f3!#8S$1<Q48!t\$34Q1<O1S6pO3S6q!#}u$6XQ1Yf2Q1_Q1`O1S6rO2O2S6s!}F1i2s1v!},$si2t1o!s1$t!#9}$!uk%cQ!&?`&u!ub/!uX'1r!uX&Q6kQ6lQ6m!$SB$f2O2Q!uD-Q!u?%!$Us$[f7!u?&!t}$!tc3!t^%!tY%g04R<S6tfefcf5f4O4f0!th&!so$5O!tR$!th65R!th4jf:!th<!$Tr$[f:!thKfEf8f7f6!#E8%!$-+&7!#3k$!$,807!$+:0!#Dq&1d!sU-c!v9,!yw&7!#@}$u!#4c0!t#$jQ1kQ!&GB$7O1Q6uO3Q!&G=-Q!#H{$1@Q5U!t>08!t>'5V!so3!$Bc%!so/Q6tfjfhf:f9!$0b0:!u\7;!u\<;!u\4;!u\+;!u\%v!u\A;O1Q6v!tk11@Q5`!t60<!uT+a!sg3!$@6%!sg,Q6tfnflf>f=!$123>!u@<?!u@4?O1Q!$>-$!u4=!sJ&!tK-!sz/@!u++k!s_3@O1Q5j!s_+Q6tfrfpfBfA!#Ip,1dfB!te4CO1Q!#GP$!te=!sJ&!t++1@Q5s!sK3DO1Q5r!sK&Q6tfvftfFfE!#Ht,1[fF!x>+F!#<V4!sy3G!sS+GO!}=&mO3Q2[!~8&wQ!$9Q%5w!#3z7!sa$!%]y$2O2S6w!~D0|fL!~D2S6xQ!~G+!$]y&L!~G%S6y!#44GT7Q1Ifx!tj/fBf_O!%~I&6wQ6xfE!#93/!t@&|Q!t2/!s>,}Q!$8w'f4!#7|-3O1Q6pO!$e3&cQ1Z!#x6$Yf3Q!#7p$!sl5NO1f5!sl/4!sl64!sl%4!sl&O2f0!sm%!#Nx$!sp%OO1f6!sp/5!sp66!sp%6!t^'2[!so,A!so&QO1f8O2S6z!sr,7!sr&S6{!su/7!su%7!su&g04Ub!te'p!$D%&AQ6zQ6{f1fifUQ6z!%F4+6{O2O1S6|!#|02!$+_+9!$+,Aef1Q6f!$'qr6!$'qDQ6T!$%B+!#Kfg3!#Ja$!$'B9!#vwM6EO3Q!%,O&!$%-/!#J`W!$$n4@f4!~2$!&hS$!#3U$f!{t$!$$g+!$5,$!s5$!%-7'!#Ju4!#Jo<!$#x+9O2Q6Q!$#X,9Q!$4H$f7f;O7!#JW0zQ6|!#4u0eO3O9f0O4i2u2Hv!uI$ui2v2Bt!s2$v!#FO11!#r%17i2w2Hc!sR$wi2x2Ho!s2$x!s+$!&'5$tO4i2y2_!#F{$yi2z2!#xX%z!#JjD{2L!s2%{!sRE|3!#yK&|!sSE}2!#yJ%}!#J<>2127!sL$;i2~3HW!#H]$~!sY=i302r!s_$3!t,%Xi312H!s^$3!#M'$!s>%1Q2_!$~T-322TC!s^$2i335ATOPR!s5$3i341D!s1$4i352WG!sr$5i362W!z[$36!t^'1!#LO:372DJ!sR$7!sRE82WR!sR$8!sRE94Hre!xV$39!vgBHi3:2HW!sR$:i3;2WM!s2$;i3<2M!|]$3<i3=2S!y@$3=i3>2G!tX%>!x?D3?2A!sR%?!sRE@2G!y?$3@!sREA2CX!sR$A!sREB2WF!sR$B!sREC1!v%%Ci3D2m'!s2$Di3E1m!s1$Ei3F2s!}<$3Fo").
Qed.


(* [comment removed for export] *)
Lemma rmrep_set_tick : forall st m t, rmrep st m -> rmrep (set_tick t st) m.
Proof.
  intros st m t (WF & CX & GL & AR & GR & SH).
  split; [exact WF|]. split; [|split; [exact GL|split; [|split]]].
  - eapply rmrep_ctx_ext; [reflexivity | intros; reflexivity | exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [intros; reflexivity | intros; reflexivity | exact (AR a ar Ha)].
  - intros b gh Hb. eapply rgroup_rep_ext; [intros; reflexivity | exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity | exact (SH rid r Hr Hk)].
Qed.


(* [comment removed for export] *)
Lemma rwr_at_bytes_exist : forall m a n,
  wr_at psegs m a n -> 0 <= n -> (a + n <= 0x10000 \/ 0x94000 <= a) ->
  exists bs, length bs = Z.to_nat n /\ bytes_at psegs m a bs.
Proof.
  intros m a n (A0 & An & W) Hn Himg.
  assert (G : forall i, 0 <= i < n -> exists b, mrd psegs m (wa (a + i)) = Some b).
  { intros i Hi. specialize (W i Hi). rewrite ref_wview_overlay in W by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa (a + i))) as [b|]; [exists b; reflexivity| exfalso; apply W; reflexivity]. }
  (* [comment removed for export] *)
  assert (REC : forall k, (k <= Z.to_nat n)%nat -> exists bs, length bs = k /\ bytes_at psegs m (a + (n - Z.of_nat k)) bs).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
    - destruct (IH ltac:(lia)) as (bs & L & B). destruct (G (n - Z.of_nat (S k)) ltac:(lia)) as (b & Hb).
      exists (b :: bs). split; [cbn; lia|].
      change (b :: bs) with ([b] ++ bs). apply bytes_at_app. split.
      + split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. destruct i; [|lia]. cbn. rewrite Z.add_0_r. exact Hb.
      + cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. replace (a + (n - Z.of_nat (S k)) + 1) with (a + (n - Z.of_nat k)) by lia. exact B. }
  destruct (REC (Z.to_nat n) ltac:(lia)) as (bs & L & B). exists bs. split; [exact L|].
  replace (a + (n - Z.of_nat (Z.to_nat n))) with a in B by lia. exact B.
Qed.

(* [comment removed for export] *)
End CANSEC1.
