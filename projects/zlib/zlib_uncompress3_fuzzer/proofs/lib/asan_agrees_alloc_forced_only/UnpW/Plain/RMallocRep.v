(* reloc-zl14c 4db02385cf74ac1db722ef8ccb1ed036 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Export MallocRep.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Export PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocRep () := KReplay.lz_vm "#$pUI99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4Spec6M!s>$6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!v2~oc4aptr!w=~loc4meta00!u`<3nat!sE/!w74Z00C;!tptUnpW5Plain:R!tw%Rep7CANSEC15rmrep!wAu!v1&9!t?+9meta_slot!v>25Logic2ex00!we~!xp$re!we5!tM%3and!sA:2eq00C3!|W%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!xi>N00C!}c&7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!}^~loc7s_areasK!#36B1C56Stdlib6ZArith6BinInt1Z2le!#5+=Z!s`@t!uT~loc6NSLOTS!#5A~oc4aadd!uZ<3add!tN~loc8AREA_HDR!tR=mul!tR~loc9META_SIZE!tS=pow!y>@2!#4>t3Lib5Cells4cell!#;;v!t1,7cell_at!#8+~!#8+%:meta_cellsK!vS~!vS%2!uG~!uG'2wz!#5>~oc7m_freed!t4~!t4%avail!#?z;4list!zE~lls8!zE$upd!#<M8or!#E[-!#Ai62!sEA1!#4|~oc8upd_metaC4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_mem!w-y3Mem2wa!#9L~oc4conc!#6K;6of_n!#3qv!uV'3le4!#GC~!#GC6;rregions_wf!tJ~!tJ89rmrep_ctx!tH~!tH8=!tH%globals!w:~!w::!tL$area!tJ~!tJ9<!up&roup!tK~!tK@shadow!tK~!tK8:rarea_conc!#WA~oc6!|`%00C!#7z;fs!#HS~loc9s_!~6&!#Ic~oc6r_base!u`=sn!#>=~loc;round_up_pg!t8~loc5r_len!#8m<moduloC!#T&7not!z3~!tk$kind!#\P~!x]&kindK!uA~!uA+3!#<Wx8RunConst4ATOP!#H5uCommon7RunDraw:atop_range!#azF1!#:&~!#:&8area_lr_lo!#K:~!#K:%5!t7%!|278eq_ind_rK!#]9:1!to~!to'9conc_aadd!#^N/7is_Some!tj:x01!#5Y;6length!s`83and01K!#L$@2I4!#3y%9micromega:ZM!s1';!#46$!v,$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL5!sOK7!uFN!vfC1!sr66VarMap1t03!sD@2!sD@1I!sD?!wZ75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#Rf<uni!t\?4ki!zL%!t|D4K!t|L!su77EnvRing5PExpr!yLF3Op2!wg8!sp23K!urA1!#eHC2!t3E!v?G5!uII5!t<E5!x\<8B!t<&!sH6!|1-CZ!sT$Checker_sou!y9?bool!#WR=!sF%1!t@A=!t@0!sR6!|%&4fi!#DKv!#ST&:!#6v$_le4!#:w~!#:w&wr_in!#Q~~!#Q~=ctx_ex!#E8~loc4mctx!#E7~lloc3!#Uc~!#Uc9?!vc,frame!tN~!tN8C!#W3/!tR&!x9~oc4optr!{{~!{{'2pw!#KV~oc6m_prev!#kV~!#kV$1!u>~!u>%nex!#Uj~loc5m!#eux!#Gj4meta_word!#b0~!#b08area_rep!$$\0decide!s:0:!s:%_re!#mP26Specif7sum!#;U$!#Ku76!#Ku$!sB87f_equal!#:{x4Step8rw!#t:$C:!w%~4PImg5psegs!#T<~nst6SECRET!|u~loc6a!|u~!|u'8a_nslot!#_`~loc<get_!|w$rec!#5W~!#5W$5!#Az~!#Az&zeros!|C~>!|C'!#<S%!#`Y14Znat5Nat2Z9is_nonneg!#Q`J4!#IB=3Pol!#KC-!$&g53!#JPH!#KCF3!#HA5;ZifyClasses7rew_iff!sMB8or_morph!sNB5mkrel!#5^8iff_sym!w/>7inj!t[:9SatDivModCZ_mod!wW&!s,&!#e^;>pow_po!x-'!#}$74True00!sj<:pow!t6C7div_mo!$3L=div!sC<=mod!tt$bound!sMAneg!sM25!v?$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v6=1!}9y9LiaTuning9zify_done!#Q@;:comparison!wn>7!sL%eK!#QG?!#[l/3!|PF7!sJF6!#TjD7!z:85False!$,f~ls:!#5<$siz!#Jh~loc8aptr_eqb!#o}<!$Bf%!#7|~!#7|&write!vv~s5c!vqy!#;Q3=!vv'_refl!#EW;sym!#ZJA2!#hf;4and!w}=3!xB?7eqb_neq!sG,N!sG+Nat1N!sd1!sC28!uM'!u1=prod!#l]~!#l]'@!#A|-_upd!u+<!{-&!#lo8or02I!uDA0!#o[;trans!w2<4of_N!sD34Znat3N!#<,,!sG;!#@W-!u0:!#sz~!#sz7=!#Nd'_ext!v685proj2!wS<!z?+!#[q~!#[q7!u0+!#Dp$!#AQ@9not!#AzG9and!sO'!y<7iff!~g%!$1#~!$1#7wr_in_oth!#fH7!u:/6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#EKDapp!#cw~oc4ghdr!#cw~lloc8s!$6J~!$6J=>r!tF$!}<+!$#^~!$#^7!tM%conc!$7p~!$7p8!uq+!#9Y~!#9Y%;lr_lo!xT%!u`~!u`8@!xS-!#4_%!#3e59False_in!#`>~!#`>7?r!$=b$!zD'!$<G~oc6!t;%!~1~!~1$:get!$@2~!$@2=A!vn/!x_$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Definition RCTX : Z := 0x93330.
Definition RMLOCK : Z := 0x93328.
Definition RLIBC : Z := 0x932b8.
Definition RNEED_LOCKS : Z := 0x932bb.   (* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition RSIZE_CLASSES : Z := 0x1245c.
Definition RDEBRUIJN : Z := 0x1243c.
Definition RSMALL_CNT : Z := 0x124bc.
Definition RMED_CNT : Z := 0x124d7.
Definition RGOT_SSP : Z := 0x21cb0.      (* [comment removed for export] *)
Definition RSSP_GUARD : Z := 0x93298.    (* [comment removed for export] *)
Definition RATP : Z := 0x73030.          (* [comment removed for export] *)
Definition RERRNO : Z := 0x72f8c.        (* [comment removed for export] *)

Definition rget_meta_entry : Z := 0x1969c.
Definition rmalloc_entry : Z := 0x19e5c.      (* [comment removed for export] *)
Definition rfree_entry : Z := 0x194d0.        (* [comment removed for export] *)
Definition ralloc_meta_entry : Z := 0x19b84.
Definition ralloc_slot_entry : Z := 0x1a1cc.
Definition renframe_entry : Z := 0x1aa70.
Definition rnontrivial_free_entry : Z := 0x197ac.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition rlock_entry : Z := 0x20840.
Definition runlock_entry : Z := 0x20ac8.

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
  ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#3J-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000g001WS10g002:S11g002XS12Q!s%1g003=S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003bS1;Q10Q11Q15!s\%<O1pB1!tB%4DS1=g005gS1>Q1>!s?+7LS1?g007kS1@g008IS1Af5f4O2g00:?f6!s1&;lS1BQ1=!s%$Bg00<FS1CQ1CQ1BQ1@Q!sd$=kS1Dg00>FS1EQ1;Q1CO1g00>`S1F!s`$Cg00?4S1GQ!t^$?Hg00?fS1Hg00@DS1I!so%@]S1JO4S1Kg00A6Q1HQ1Ig00AWS1L!t=$Jg00B5O6S1MQ1CO4S1Ng00BSS1O!t7$KQ!s?+Pf2g00BlS1Qf:O1O6g00DRS1RQ1Cf1O2S1SO3Q1DQ!u2$E4S1Tg00EPS1Uf0O2S1Vg00EnS1Wf0g00FJS1XO2O2S1YQ1EQ1=f8g00GoS1Z!t8$IRS1[g00IoS1\g00KVS1]g00L3S1^f0!sa%_O2S1`O3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2!tp$TQ1Uf3O2S1aQ1Wf3g00M[S1bg00N8S1c!yU$!yM&dQ1cQ!yD%eO2S1fO2O2Q1>!u'$;g00NVS1g!wg$P9S1hg00Q]S1if:f0O2f6O2Q1RQ1gg00SKS1jg00TnS1kQ1?Q1@f6g00VTS1lf0O1!s:&0Q1lf1!s512!s513!s514!s515!s516!s517!s518!s519!s51:!s51;!s51<!s51=!s51>!s51?!s51@!s51A!s51B!s51C!s51D!s51E!s51F!s51G!s5,g00X:S1mfHO1Q1lfIO1i233n22i243n23n0112300020010124i253n21!s>$5!s>,3i263n20!s>$6!s>,5i273n19!s>$7!s>,6i283n18!s>$8!s>,7i293n17!s>$9!s>,8i2:3n16!s>$:!s>,9i2;3n15!s>$;!s>,:i2<3n14!s>$<!s>,;i2=3n1!uN%=!s>&112<i2>3n12!s>$>!s>,=i2?3n1!uf%?!s>,>i2@3n1!uf%@!s>,?i2A2n!ue%A!s=,@i2B2n!ud%B!s=,Ai2C2n!uc%C!s=,Bi2D2n!ub%D!s=,Ci2E2n!ua%E!s=,Di2F2n!u`%F!s=,Ei2G2n!u_%G!s=,Fi2H2n!u^%H!s=,Gi2I2n!u]%I!s=,Hi2J2n!u\%J!s=,Ii2K1n!s<$K!s<,JS1ni2L3off!sA$L!sA,KO1O1O2O3i2M2mrpB112M!#3;$g00Y`S1oQ!#3;%Z@S1pQ1if;f0O2f7Q1jQ1kf6!sh$3!s?%8f0!su%!so%g00[eS1qQ1EQ1?f7g00\?S1rQ!s%gg00\^S1s!#5T$tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20!u4$!s$4S2!uI$!u+%!tF02!sJ-2O3O2Q1Ag00]=S23f:f9f<O3g00^dS24f;g00_hS25Q1[g00aES26f<f:O2g00bhS27f8!vN$1g00cHS28Q1kf7!vp%O2!#=M$!s+5f0!#=,$Q!#=$0Q1DQ!#<v+Q!#<q&Q1NQ1Pf2Q1Qf<O1O6Q!#;G'!#:o&:Q!#::&!#:5&!#:/&!t4S3Q1Qf=!t49;Q1Zf3Q1_O2!t;7!#;7+7O2S29Q1Wf7Q!#:e1!zK$Q1hQ1if>!zF$:!#:V&!zN%!#6?%:Q!#:G&n!{Y<!{S/Q!{N&Q!{I%?!t%$;!{I&:O!{I+?f<!{I1Q!{D+;Q!yK-;Q!y4+Q23f>f=f@O3Q24f?Q!x}$Q26f@f>O2Q27!w]$2O1Q!xn%;!xnG!wWK5Q1Qf?!wW9=Q1Zf5!wW6!t&J6Q1Qf@!t&%RQ1Cf2O2!t12>Q1Zf6!t14!xZ,;O2Q1Wf;!xW?B!wT$>!xW8>!xWaC!t%$?!xW&>!xW,Cf@!xW;?!xW/?!xW1BfAfD!xW%C!xW,DfB!xW%@!xW0?!xWG!wJB8Q1QfB!wJ-4!wJ4@Q1Zf8!wJ-!sxA9Q1QfC!sx-5!sx+!w{'1O2S2:Q1Wf1Q!#GC$!t9&AQ1Zf9Q1[Q1\Q1]Q1^!sR%;O2S2<!tN%!sm,?!xj%?!xj?F!wg$B!xj8B!xjaG!t%$C!xj&B!xj,GfD!xj;C!xj/C!xj1FfEfH!xj%G!xj,HfF!xj%D!xj0C!xjG!wj<;Q1QfE!wj-7!wj44!v{%4!wg1DQ1Zf<!wg04O2!s$$!wa'!sg'5O2S2=Q1Wf5!sj1EQ1Zf=!sj0!sR$>O2S2?!tW+!sk$C!tT%C!xQ?J!wN$F!xQ8F!xQaK!t%$G!xQ&F!xQ,KfH!xQ;G!xQ/G!xQ1JfIfL!xQ%K!xQ,LfJ!xQ%H!xQ0G!xQGDQ!#;0'!w&/HQ1Zf@!w&08!wn'!v|,!vR$WfF!v|?M!uy$I!v|8I!v|aN!t%$J!v|&I!v|,N!w?$!v|8J!v|/J!v|&fIQ1AfOfN!zA$g00dfS2@fPO1!s5%fbS2AfPfO!sF'h\S2BfO!sF'jZS2C!sF/lVS2D!s7%g00nSS2E!s4%!s$'!x>&OfNfQ!x>%P!x>,Q!so$27fM!x>0L!x>'f0Q2@fR!tL$Q2AfSfR!|J%2B!s<+C!s<-D!s2&2E!s/%!tS,!se$TfS!se+S!se+!s<,D!s2&2E!s/%!u80SfRfU!u8%T!u8,U!sW%7fQ!u80P!u8/AfVfU!tG+V!tG+WfV!tG+!s2%2E!s/%!u+-BfW!sW+XfW!sW+!s2%2E!s/%!tv-WfVfY!tv%X!tv,Y!sU%7fU!tv0T!tv/BfY!t9+[fZ!t9+!s2%2E!s/%!th+Cf\f[!sK+!s2%2E!s/%!t\+[fZf]!t\%\!t\,]!sS%7fY!t\0X!t\/Cf^f]!t,+_f^!t,%!s/$!s=+`f_!s=%!s/%!tB%_f^fa!tB%`!tB,a!sQ%7f]!tB0\!tB/Dfbfa!sw%cfbO2g010PS2FfdfZfVfAfNO5Q1Bg012KS2GQ2GQ!#=x'2G!#94%H!s=$G!#_B$Q1LQ2GO4S2HQ1O!s:3Ig0142S2J!s?$@f[O3S2Kg014OS2Lfe!#9n&2Gf0O2S2M!#4B%EQ1@Q26fe!wG%[g0167S2Nf0O1g017\S2O!sy/P!#4|/Q2P!v_%1T!v:$PQ!#]v%!s%28!v9$!s$+S2QO2S2Rg0189S2Sg019cS2Tf0!sD%!{I&!tk$g01;GS2VQ2PQ!s]%WQ1U!tR$g01;gS2XQ1Eg01<@S2Yg01=fS2Z!u5&?KS2!u,$\!zM%1W!u'$!uT$O2S2]!uz-V!s>&!t4$!t1&!uL%!s=&UO2S2^g01A1S2_p,2rc!sl%`!{1%S2a!|~'O2i2N1!#aY$NO2Q1BQ!xR@2HQ2IQ!x'+\O3S2bQ2Lff!w~$!wt4ff\!wt$!tj+O!s`/c!wj2c!wj0c!uW%!w'0!ut$!s?%S2d!us%!uD/!u?%!{{&dfcff!{{%e!{{,ffd!{{%b!{{0a!{{/!uvK^O3S2eQ2Lfh!uv9h!}z$!uv6!s`$f!uv2f!uv0f!uv;!s?%S2g!uv5!u-J_O3S2hQ2Lfi!|~-!y:$i!u82i!#3l$!u8$1!u8/!sj$j!u82j!u80j!u8&SQ2Tf!|_&k!uD3!sK%S2l!|<'Q!|7$Q2YQ2Z!tA%!|$$m!|$21!{:%n!st1!ts&!|$5!s=$kO2Q!{x0o!{x'p!v`,!yR$hfgfj!yR%i!yR,jfh!yR%f!yR0e!yR-!wDFaO3Q2Lfk!wA-3O2S2q!wA2lfb!wA+4!wA/bO3S2r!wA2r!wA0r!wA/4!wA%s!wA3!sK%S2t!wA84!wA+u!wA24!v[%v!wA34!wA9!s=$sO2S2w!wD1x!wD'y!z~3!uv$mfc!uv+5!uv/cO3S2z!uv2z!uv0z!uv/!#tt$2{!uv3!sK%S2|!uv85!uv+}!uv25!u5%~!uv35!uv/S30!uy,!s@${O2S31!uy03!un&S33!z=0lfkfn!z=%m!z=,nfl!z=%j!z=0i!z=2!v[$ofe!v[+7!v[/eO3S34!v[2!sC'fO3S35!vh/35!vC%36!vk&8!vk$37!vk2!sN&!vh88!vh'38!vh28!u|%9!vh38!y`98O1Q!tH$!vb0:!vb';!y[-!uN1gO3S3<!uN0<!y8/9!uK%=!uK3!sK%S3>!uN89!uN+?!uN29!th%@!uN39!uN99O1Q!tK$!uN0A!uN'B!y0-pfofr!y0%q!y0,rfp!y0%n!y00m!y0/!v01iO3S3C!|B0!sA'jO3S3D!v=/<!v=%E!v=3!sK%S3F!v=8<!v=&!v:2<!uT%G!v:3<!v:9<O1Q!tH$!v:0H!v:'I!x`/!u;-kO3S3J!u;/=!u;%K!u;3!sK%S3L!u;8=!u;9=!tU%M!u;3=!u;9=O1Q!tH$!u;0N!u;'O!xM+tfsfv!xM%u!xM,vft!xM%r!xM0q!xM2!uu-mO3S3P!uu/?!uu%Q!uu2!sX+nO3S3R!v&&S!v&8@!v&9@!uD%T!v&3@!v&9!s=$!ta$@!ta%U!v63!#Ou%S3W!t{;oO3!#3u<A!tu+S3X!tx0A!t-%Y!tx3A!tx9A!tx+A!tx%Z!tx3[!tx'\!x-&xfwfz!x-%y!x-,zfx!x-%v!x-0u!#7_4!uZ-q!uZ?D!wQ9D!te%!#JM3D!uW9D!uW+D!tY$!uT2^!uT'_!tM3E!w%-`!tP0E!sm$!tM2E!tM9E!tM+E!tM5!tH%a!vv&|f{f~!vv%}!vv,~f|!vv%z!vv0y!vv-!u+/G!u+&S3bO1S3c!u/0H!u/7H!u/9H!u/+H!u/%S3d!u25e!t-0I!t-7I!t-9I!t-+I!t-'f!t-1!v5%p+01Ap+01@p+01C!v>$p+01B!vA+!s>$!sM$!vG%~!vG0}!z?/!tw'K!tw7L!tw9L!tw+L!|0%g!x33!so3M!so9M!so+M!xy5!uc,Ep+01Dp+01G!uc+F!uc0G!sM$!uc$!v2%!uf-!v9$!}&8NfO!tf9P!tf+P!wP'h!ti/g01BU!s4&!ua$T!#VX9!s%Tg01DAS3iQ!s%812Q!sA;!sS6!$7+$3jO1S3k!u>$1S3l!s/%!s$,S3m!s93!s$U!#3H0nQ1T!s8,!v9k!ue@!u:fS3oO2!xJ$DfS3pp+01K!|R$f|fRfgftfNO7Q1Tg01FbS3q!#eo$!yF$RO!#H9+!},%3!sq&HKS3rQ1=Q1Z!}Y%!#kF-y!#38$sO2S3t!sK$!zY%!{9$Mf0O2!{H,M!{>%2S3u!sj0z!#3~&vO3i2O1gpB012OQ3rQ1@!se,L!{l%2Q!t<%w!sC$EQ1@f0Q!sa%P1z!sa$Pg01HiS3xQ1@Q3wO2!sh'Q3t!uI$IC!sw,Q3s!t8$!#RZ&RQ2GfSO2S3y!s;'g01K0!#`g%i2Q1o!t4$Qg01KES3z!#\h&E!sk2TO2S3{Q2MO3i2R1x!s\$RfSQ3x!sP+3yO2O4!#Sx:!uh%3Q2!ty$LO1O6fOO6O4O!uF$JfpO6!w80!sN$JO2Q3wO3Q!ti,D!tl0!t;=D!t;+NO1O6S3|!#[a+TQ3q!#o~$!wX'N!td%!#4a&J!|I%}O!#Kt-}Q27g01K_S3~Q1<!#4~+!#8o%O1S40O2Q2^O2!sZ$UQ40!y#%!#^T&fT!wg$?Q1v!s+$!uC03|!w4&UO2S41!tz/UO1Q!t\6!#by$!{]&U!#5}'U!t^%S42!tW+!sR'!t[-Kg01L?S43!voJCO3S44!vr&MO1O6Q3{O3S45!tv,T!vr/!|3$KO2S46!vu&I!te%7!u?/47Q27Q1vO1S48!uC+T!uC+T!uC'9!vt,8O2S4:!|x$4;fP!|m,!}E&c!#4U/!#6y%4<O1S4!#KH$4>!}g$!sN2!$GR'4?O1S4@O1S4!#EL$4B!~9'Q!$'7%!w]+1[f0!yL04!#O8/4C!t}$Q!wR$!u&%!~7%!~r-!ue&O!w22D!t<8!t?%1[Q!u:%4Bf{!v#%E!z|24F!tV0F!tV;!#wa&!wg$!#wd,!s6&2!zF3!tQ$!z2/O!}'0O2Q!tY5G!tY0G!tY4fm!tB,!#y8%!#7O-E!uf0|!uf%HO2S4I!#7O2P!#7O0Pp+01!v#$!sg-}!{n&!uO-X!uO2X!uO2G!uO$!sk/~!x~&!u^%M!u^%J!u^0JQ!{8-X!{8+!#sv$!us,i2S2HGpB112S!#8~$S4K!uK0OQ4I!uL/Op!#B?%4HO2O3S4L!#3]%2!$J?$!#~e4p+01Rf0O2S4Mf1O!#~k61!#~kCS4N!#~n>p+01Sf0O2f2!t#%p!#6{%!#~t$!sE$!wi'1!#~z-!wK'Z!wK2Z!wK2IO3S4O!wN1p!#G~$!wQ&f2!tv%!#sp/4P!wN/Z!wN+Z!~9%Q!wQ0T4Hupd!th$Ti2U3Hat!s3$U!w`$LS4R!v};Q!v}%SQ2!v~4m!#t[$O1S4TO2S4U!ve=4M!x3$!v]'M!s\%V!v`+R!xn$!#tB%4W!so,@!s%/g01LZS4Xg01M:S4Yg01MfS4Zg01NRS4[!sI%O;S4\!sW$uO2S4]Q!s?+dS4^!s1%PMS4_Q1@Q4BO2S4`Q!sX&rQ1s!tR%aO3!s;'sO2S4bO3S4cO3g01Q6S4dO2Q4XQ4YQ4Z!t/%!sT'vO2S4e!s:'^!s+$!t-+tO2S4fO3S4gQ!sy%hO3Q4dO2g01QbS4iQ4YO1O3O3S4jQ1o!s5$g01RBS4k!sr$k!u8%R`S4lQ1@f4O2S4mf2g01S>S4nQ1@O1O4S4of1!sT%Q!sO%5O2S4pf3Q!sJ-qO4S4rg01S\S4s!s=$g01T:S4tg01T^S4u!s;'UIS4vg01UhS4wQ4wg01VHS4xg01VhS4yQ!sQ&Q4vQ!sG$Q!sB$WLS4z!u%%X7S4{!u}$3O2S4|g01XZS4}g01YAS4~!ty$!sG%!#:R%2S50!s9&!#;8&2S51O3S52O4g01YdS53O7S54g01ZDS55Q4wO1Q4t!t]7Q!tt9Q!to$Q!tO%51g01ZfS56Q1@!#]J$57O3S58Q4}!tZ&4?O2S59O4Q!tK%:Q!tFAg01[IS5;!tbU!tT%1UO2S5<!tO,14O2S5=!tO&!siB=g01[mS5>!st'cQ!#OM'!#>w$!}D$5!uK$@!sz&O7S5A!uM+!u1W4|!t~$~!vy-2!s/'!tV$4>O2S5Bg01\TS5C!s?-BO2S5DQ5=!{n$5EO3S5FQ5BO3S5G!uk'!tbX!tM%G!v$,14O1S5HO2S5IO3!u$,50Q59O3S5J!w'I!wc$5I!y%+KO7O7O8O8O8g01]7!sb,xO2S5Lg01]Yf0f2Q3xg01^KS5Mg01^kS5NO2Q1EQ!s6$_Kf0f2O2Q5NO3dg01`7!y#%f1O3O4S5Oi2V4__ffpB212Vi2W8__varmap!s8$Wi2X5__wit!s5$Xi2Y4__x1pB012Yi2Z4__x!#Aj$Zi2[4__x3!s4$[i2\4__x4!s4$\i2]4__x5!s4$]Q!#7>0Q1Tf0Q1[f1f2O2S5PO2S5Q!#:F$f!#bI$S5Rf5O2S5SQ1DQ!$B?&5?O!sW$!#f_$Tf3!#;o'f4!sU%U!#@+/6O2S5VO2S5WO2S5X!yZ&Y!#;^-5YQ5HO2!sj%7O2S5ZO!#H1&!xW%[!#DU$!$@+512Y!s+$Z!s+$[!s+$\!s+$]f0Q4Qp+01AQ4O!#<`&!#=t$f7fJfxO8S5\i2^7__arith!w6$^!#>E+Y!#>E1Y!#>E1H!#Bj2p+01@!#>B$S5]Q27Q2!}^$^O2S5_!ui0_!#>I-Y!#>I'Y!#@o%5`!#>I'e!x/$T!s+$Up+01Lf1frfqO8!s9$Sp+01Mfsf2O7i2_1H!s<$_!#Aw$!#FI,2!#FI'4IQ4KQ!#C1+2Q!#?264SQ22!#>~2l!#>~'5aO2S5b!#>~@2Q4VO3Q!#>\;Q!#;w+Q4rQ!#:m%!#8Y:54!#7[AQ!#7}CQ!#5xm5F!#4B,!#Ny$jO1S5c!v>%dO2S5eO3S5f!#5VefQ!#5C&!#55+!#4`-Q5LQ5O!#3X$!#3L$!#3C$!#3;$!#33$!#3'$!~{%!~s95QQ5SQ!~:15XQ!uB%g!z~0g!}i%!}`$!}UYQ5\!}#:!|I&2O1S5hO2S5i!tI0i!|I%!|1Y!|+,n2001000010211000!s'$Q3ufLO6Q46f0O6O4Q1DQ45Q4;O2eQ!#Ye1H!xX%jO2S5kg01`VS5l!sB/O6O4g01b;S5m!tR$Q44!#Vf%5kO1O4Q1=Q!#_9$!#Mf%f0O2S5nO2i2`1q!t{$`!#Ph-!#iq%Mp!#]/&OO3S5of0O2Q5n!|u&`Q43Q2@Q5oO!$Ef$AQ5o!#j?%N!#j?/O!ss$!#PK'K!#4&$p!#jB-J!u[%qO3S5rO2S5s!sy$BQ5rO1S5t!s4$CQ5oQ!sE%u!s7$D!s7,vQ2E!s4,wO2S5xO2S5yO2S5zO2fkQ43Q5sQ5zg01cd!sR$oQ5r!#<V$ebg01gG!uC$O2f0g01hiQ5o!uC%5pQ5q!#[d/EO3S5{fkf1fgO8O6!t'$tQ5yg01ji!uk+!sa'!sQ&cO8!sO$uQ5x!$Wg&!$W{;1Q1Q!wO&!sr%p+01QO3S5|!$X8,!x8$}O3g01lmS5~!st$!x8%:g01nPS60!sl&R!sg$p+01TO3S61!x=$60!s7$f0O2O3!$jh$3xQ1:!s?&U!t5$=f!#`g%!yA%f0O1!sL0SQ55Q1=!#U=$n10112Q00021012200i2a2q0!sb$aQ5~!tk%Q!tf+!ta$P!sn$O3S62!tf-S!tf%!z-&1>Q3r!tD,Tg0206S63!#P,%64Q1:!#8n-4XQ1gg021[S65!u'$!s8$Q65!tK,S!v8+UO3S66g023>S67!$=C$!sY2!sE$4cS68!sE2!#RW'!#G[%!s=1l!s=265Q1kg026GS69!sB,i!u+$O3O3O3S6:O3S6;O3O3!tQ/!wZ%63!tN'S6<!sE6!u4+S6=!sE6!u4,6:!t='>O3i2b1b!wl$b!w-1Q6!#d}%S6?!w%7Q!tS-!w,$!u-&6>O3!sv9!$uo%S6@!svB=!t#2!t~&!t%0x!sd35Q64!s40?!s40@!s4+4T!s/&5a!wa/Q69!#?h&!w\1!s$&2!xz$1!u=+f!s1+1O6!sB'7!sB,7!sB33!sB,3!sB+!#@g-iQ!}U&!#XT$!}U&S6A!#9z$MQ1>Q6A!#@|%2F!sJ%4f3fpf2O5!$M&R5!#mR'U!$J27!s@$f5!#Dw'!$J5/5O3S6B!$=306B!#<9-6B!#I`$6C!$J84!sB&Q!}4%D!$M05O!$OIS6!uE+V!uE+S6E!uH3V!%1Z$!uH56O3S6F!w7%G!uK-FO2S6H!uN-F!u2%!uK5F!uK/I!uK6g0284S6J!#43%T!#48'V!$#J'U!#<1/V!sM$O2S6K!#<4%R!|O%L!#<4-QO1O1S6MO3f6f5O4!$P#N8O3S6N!vW&X!xv<Xf8!vT9!sf$O!xv2O!xv0O!vN;O!$%>,!$P&U9O3S6P!u1&YO1O6S6QQ!$O~2!sC$f9!u4+!$P%/!si$R!u42R!u40!$9_$Q!$Ou3!s?'!u4%!$NT+!xL+Xp+01Wp+01Z!xL+Y!xL0Z!w:%2S6S!xL&V!xL%T!xL/!#u>$3f:f9!xI$!v8F;O3S6U!v8&[!xC%q!v55\f<!v5+!$Nu/<O3S6V!v52V!v50V!v5&!$Ni2!s?'!v5%!$ME7p+01]f=O2S6W!tL&!$MK/=O3S6X!tL2X!tL0X!tL&!$M?2!s?'!tL$!$Kp'!wY+\!v-$p+01^!wY+]!wY0^!sM$!#F2'ZO!$1K1!#SI$3f>f=!wS+!uJ'_!$wq$!uG$!$L7/?O3S6Y!$L79@O3S6Z!uT0Z!u;%!$L$3!s?'!uT%!$Jb<AO3S6[!sy0[!sy&!$JV2!s?'!sy%B!vM1`!uL$p+01b!vM+a!vM0b!sM$!vM+^!vM3]!vM&BfA!vM%!tw1CO3S6\O2S6]!tz,!sD+DO3S6^!u/&!$IH2!s?'!u/%!$H&:EO3S6_!si&!$Gv2!s?'!si%O!up/dp+01cp+01f!up+e!up0f!sM$!up+b!up3!$`4%fFfE!up+!tg-GO3S6`!tg&Q!tg2!sL+H!$B7/!$E;<IO3S6a!sQ/\!uB,hp+01gp+01j!uB+i!uB0j!sM$!uB+f!uB3!$[|%fJfI!{[/!tO-K!tw1_Q1DQ3`Q3a!tU,lp+0!su%n!tU+m!tU0n!sM$O2S6b!tX&j!#5e$c!t[/i!#;3$dO3fNfM!t^$3cQ3eQ3pp+021fQfPfIp+01NfOfEO7Q!#UU$IO!$5P&I!}R/Q!$5M&29n!uO$=fR!v,%3S6eg02:!%O#'EQ1=O1Q1K!sH'6!s^$:ZS6fQ6eQ2XQ6eO1O2Q6f!sq&S!u$%3S6g!sE$gO1!v0+22!t~$p+024!v0'23!v0/!s9%!#|m'20!w_3o!w_&TfS!w_+=fT!vY%3S6h!#_{$!w@$!u9'!#Q+80Q1Qp+026!#Pr,U!#4`$!#9eD1O3S6i!#9e$27!$ac,O!sh+!#5z%28f!}_$!wN$P!wN/2O3S6!$e{%!#3'03O3S6kO2S6l!|T34O3S6m!z8$S6n!#cl%R!y7%oO2Q6DQ!$1$0!$,Z$6F!#5>/2;p+02:p+02=!wO+<!wO0=!sM$!wO+9!wO22!$\Y$6pO3f7f\O4i2c4LRa'pB112ci2d4SaL!s4%di2e4Sa1!s4%ei2f4Sa0!s4%fi2g3C!s]&gi2h4Hr!s4&hi2i3H!s3&ii2j2a'pB012j!xD=!xf&!xG$5!xG-T!xGJ!}F%3S6q!xJ&6!xJ-N!xJ4!}i$m!xM+OO!#iG0mO3S6r!xP6!~Z$O3S6sO2!xP2!{K%3S6t!xS&u!xS&!#Fq%vO2!#4<4!|9%3S6w!#4B,!xv%S!xv+S!tl12!{&$x!~i&;:S6y!vs=22!vs&!%D7%!sN'!wN+f0!w0&\O2S6z!#Qj%Qf!wG&!ug%2S6{p+01f!#Ok%!sl&6{!sb&[!wl-!t-%!sb'oO2S6|!t>/!sC&f^O2S6}O3!{B,>!z}+@!{B+?!{B0!uu$>O2S6~!{E&!$^6$70!{H/!%B,%!xt$f_O4!%6]66|Q6z!u&9!%AF$!tr$]O2S71O3g02;VS72!sR,C!s1,;!%GV$f0f0!w7$!#\L6k1!#Ru$k!t4,1O2Q6}f0!vq&!s:%f^!tb&!s5$2f_!#^0$!s7'3f`!#n|%CfaQ1C!vZ,A!v=+!$Qg'2!$Qg/2!sg$A!~v+?!vW%3!vW/>!zh$74!vZ%9fbO!#vA$2Q6y!tP&4!#aH2!uE'5O2Q5!x=0B!tf+D!ta+C!ta0D!sM$!ta+@!#4Y2?!x7,:f1!x7$12ii2l3ar!#3X$l!tZ84O2S75Q75O!#Qr'29!ts$!~;&Q1Dg02<3S76g02=WS7!tO$B!vI/9O2S78!#^N1??!$NF&!vH$9!#]Q12Cg02@eS7:p!#4v%!#_g1g02BJS7;!sE'!#_o3UO!#Zq/S7<!#Zp%4Q1DQ1@Q1YQ76Q!t~%DQ!#w9%!u+$Ep!#8G%!#J3$!s0$i!s?$g02D1S7!|i$E!$<p$2;Q2<!#L`%4!#nd,0!t+,BQ1[Q78!$Pn5!$RD0S7>!$2p$1gg02E\!%SD02!sM,?g02G?Q7!z9$!uZ/@O4!#G;&!tL+C!y:/:O2S7A!vH&!w<5DQ!w7%6!w75Q!w2%!%WZ$1Q!vm@E!vm0Fp+02<O2S7B!vp4FQ!vk%F!vk&<!vkDC!vk$AQ!vJ$!ug%!|8,!z-$!|=$E!|8+D!|80!xJ$CO2S7C!|;&A!|;3@!|;,!ui$7O4f!tO-EQ7B!v_<F!v_&8!v_<8!v_GH!v_0Ip!}y$2S7D!v_4I!v_&I!v_&?!v_DF!t#,Gp+02=O2!vk0!t\5I!t\0Jp!vB$2S7E!t\4J!t\&J!t\&@!t\DG!t#,Hp!#:2$!t\,!xG,!tx$!y_$I!xG+H!xG0!vC$GO2S7F!xG&E!xG3D!xG,?p!~A$4f0!uc3K!uc0Lp!#6W$S7G!uc4L!uc&L!uc&B!ucDJ!t#,Kp!#9;$S7H!uf-!$Lg$7G!tc$!}z&!ud&L!ud0M!sj$O2S7I!ud&!$PO$7J!ug/!#yE$7KO3S7Lf0!zt8!w#&!t^$!xI$MO3!{'&?!{'<?!{'-S7M!{-8!u-&!#xm/2O!t0%2S7N!u-&K!wl3J!wl%S7O!wP%f!#7-0!t~&!uw$!wd$OO3S7PQ7=Q7P!wP&E!wP$S7QO2S7RO2S7S!wY7Q7L!$PA$!{e-!$Q:/!#o+%2L!v/&>O1O2Q1:!wb,7L!wW/CO2S7T!w,5f0O1Q!vE;!u^'!v@/EO2S7U!un-!u73S7V!u:/Q7T!u;$S7W!u>$S7XO2S7Y!uD&bQ6yQ1?!$#T12G!y5%ZO2S7[Q1?Q5m!uA$!#J&-2CO3Q7J!$Xt&!#@U$KfnQ1vQ!$$%&!so%O6!sf&L!sf0BO3S7\!|`2J!#@9'H!zu%]Q48O4Q43!uL,!vg7!wV&M!z_2!vy%S7^O4Q7Yg02HhS7_!}'&!sp$7^Q7JQ7Kf6g02JRS7`p!|B%!#K]&!|R,p-!~r%!$2v1!$Hv7xO2S7a!s:1wO2S7b!$JO&2K7S7c!s1&`!s-%LA!$E]&7dQ4eO3S7!$Ib'!$K0%Q!sZ$Q7dQ4fO3S7fQ4c!uZ%g!#9,$Q!$J\$!$Ia&!$4c+!$IW+Q4mf2!$I-%6O2S7hO4S7if1Q4qO4S7j!$55B!$@<F0!$@<&7kQ!$G_^!$Ep-4!}s$l!t$+m!t$`4|g02L_S7n!$4i&=!s/'BQ!$Da%DQ5!$MF$7o!}Y$!tF%p!uHc5>Q!$IX+7q!sua=Q!u8,9Q7l!tw+!$9XC;!xL\1!t1&g02MFS7r!sX7f8O6!tS/!xTF!$IF$|Q50O3S7s!$JM&8O8S7t!$95$!$97Zi2m4__x6!s4$mi2n4__p!$F$$nS7u!~;92:!~e%!|5%v!#V\$f2Q1[f5Q!$Dj-4O2O2S7w!#TT$W!%q$%!sV&7Q1[f8f9!#lb&29!%ki$TQ1UQ1[f6f7O!$:41S7x!$:C7!$:IC!s+$m!s+$nS7yf0Q1Wp+02=Q5?O2!#X3/EO3S7zQ2Np+01WO1Q7U!sP%!#<n'Q7Nf1fFfrfzp!$3H%25O=!$;R$i2o4cstr!s4$oS7{!$km0T!#:[/Np+02!$mB'2!$ci$7|!$k&'S7}Q1bQ!&0?%8O1S7~O2S80!$k?+2MjS81!$eQ-2!$eQ$S82!s902O3S83O2!sQ'@!#7k+Q4>O3S84!s>45dO3S85O2S86g02NQS87Q82Q83Q84Q85g02O9S88!$a-$!t=%O1Q27!sp%O!$az$?g02O^S89!t-+!#yW$!u[%!%`0&1f0O3g02P;!s1$2O3i2p1y!u^$p!s+$RS8:!uC&!tp+!$<j%!#CY,8;Q21Q4>!sA&4>O2S8<O<Q!tu?!t#58;Q22Q5d!sm&5dO2S8=O<!$sk$nO4Q86Q!#;]$J!#;]1!x5$g02P^S8>Q7zQ2QfF!#``+QO2S8?!s4'!#_y0FO3S8!$XQ%8AO2S8B!{E%g02QOS8C!xz$eO2S8!%,c&1!th$E!|F'eO2!s?'f!|K'S8F!s/'G!sN'!s\$Hg02R7S8Ig02RSS8J!t,%f1O3pB0000i2q2H!&85$qS8KQ8HQ8I!si'fO2S8L!}5-qS8MQ!tr%!zf%NQ!tg+7~!tg+!z}%!t^%O!s/'P!t&&!tR%7~!tR,!tL'Q!tL080O2S8R!tL1SQ8>!}p&\O!%+0&!w-%!s;'O2Q!wC0!s>$^!sS&S8T!#3w0g02S7S8!sf']!s{'!%3N$1@Q2Q!$-I$8VO1S8W!s<'!s|+1[Q1]Q2Qg02SXS8X!t?2O2Q8TO!$<u$!t=%T5S8Y!sL2!%1D&!tp$ZQ!#zk+!u6'_!u6+[!sT%8!#zQ$!uC'g02T\S8\!sU2Q1W!u7&2S8!#yT$!s7$!s~+`!s~+!$z#%8^!sT$!s~-UCS8_!sU2Q8V!v#&!ug+aO!%0_,!sc,iS8`!sH3!sc+!tU+b!tU+a!s8,!sm-VOS8bg02VkS8c!sZ4deQ8dQ8!#jj/2QO3S8e!t?&!w}+!sG-RO3S8f!x-+Q8XQ8f!wz'2V!s3,!tV'Q8Y!s;'Q!wk3!s~-SO3S8g!ti&h!wt&h!wt0Q8\Q!sI&Q!w]3!sp-TO3S8i!sp&j!wf&j!wf0Q8_Q!sI&!wZ1!sm-!z|$k!wc3Q8`Q!s<'!wW0!s`-VO3S8l!tO&mQ8l!sc,bQ8cQ!sB+neQ8nf4Q3xg02XUS8og02Y;S8p!{='!vR$eS8qO1S8r!v[<WO3S8s!s|&t!v[&!#o]$O2S8uf;Q!si%v!|36j!y$+wO2S8x!sc$w!sc+yf2Q8IQ8HfAf0f1!#<P%2S8zQ8HQ8RpB1!s5${fBQ3xQ8oQ!u5%1d!u5%EeS8|O1S8}Q8Of5!sr&F!sr1~!sr$L!sr&90fGQ!s[$91Q8Fp-0!#BN81!#Mu8g02Y\S92!#Mf0~O2S93!s:1}O2S94!s:1|O2S95!s:1{O2S96!s:1zO2S97!#M}&!#Ng%Q4f!$pZ$98O!$CE,!#OW,!$q;$_!si$c!&Oa$2!sY&9!#Nr3!t8$2!$Bg$9:!sE393O3S9;!s=45O3S9<!s=&!tq+!u,&yO2S9=!sZ37aO3S9>!sQ'eQ4gO3S9?!u;/!#P;%O2S9!#Q~&9@Q!$s+-9A!#PN8!s+/lQ1@f;O2S9Bf7!$r]+f<!s2-2!sS09O2S9Cf5!$s2,9DO4f1!t,<<O2S9Ef8!sy-4!s2-3!sS0:O2S9Ff6!sG,O4O4!#R2C!$pk92ZHS9G!#M?U7Q7nQ5<!#L2&6S9H!#LzH!$tA%jO2S9I!#OB,!#QH$7!$ta,!%_w$9JO3S9K!s>-4O1S9LO2S9M!#Os'O8!#PtC!s=9!u,K7l!tz<16O2S9NO3S9O!#Ty&@O2S9P!tmMg02ZlS9Q!wPV0!wP$B!$pzH!sS%e!te'7S9R!#TM_9M!xv0S9S!#W[a!#UD0!#W=,9T!#UGY!#Tm9>O6!zgHiQ4?O1S9UO2S9VQ4}!$h;%3oO2!ve-W!una~!yz&!yh&5O2S9X!$h6$9V!uy+Y!wraP!wr2Z!#[/e!#]F+9[!uyf9IQ57!un&X!#[/I!ttA9!yh,7lQ9I!#\-b!ye:?!yeC51Q5>Q!$~c,!#6,I!u0%s!$n5&g02[P!sv$!$oY$dO2Q19!#3o,O8O8S9\!#\=&!s7']!#\J\!#\B&r4__x!$k~$ri2s4__x!$lE$si2t4__x9!s4$ti2u5__x1!#OX$ui2v!s5$!#\|$vi2w!s5$!#B&$w!s+$ni2x4__p!s:%x!#AwM8Vg02\3S9^!#Q7%9_!#Fc$f6!#Ij'!#<N$`f8!#I[+S9aQ!sP19`f:!sF/b!#YV'f3Q4>!$7e&f3Q5dO3O2S9c!s8&:!$63%!s3$4Q1[f7Q5W!#^L%fAQ1Tf>!#34$!$7X%f:f<O2!$Lo$!s[$?!#Q2$9d!#_B%<!sP+>Q2Q!sQ0=!s<$f!&A&&fHQ1Wf!#^<$!s['Q1[f<f=O2!$rw$!#TT+!s+/S9e!s;5!s+J!#`-H!&Zx$s!s+$!%;7$u!s+$v!s+$w!s+$n!s+$xS9f!$L^&p+02XO2Q3n!#LN2`O3S9!#N/%9h!#QH'22!#Tz'!%W7'!#JI&!sB-VQ!sb+i!$;]$!sF&O1!s@$!sU,6p+02j!t@%2!t]$!#[U%f!sD1hO2f>fDfLf_p!$n9&Pp!$kr&Rp!$]$&bp!$JT%2POJ!#b:&y6__sat6!s6$yi2z!s6%5!s6$zi2{2z!%%;${i2|!sB%4!s6$|i2}!s6%3!s6$}!sL'~2H0!s2$~i302H!t$$!%zJ'!#c/'ap+02_!#c/']O1!y=/ei313H1!sn$31i322H9!s2$2i332H8!s2$3i342H7!s2$!tb$30i352H!u2$35i362H!s>%6i372H!tv$37i382H2!s2$8i392H1!s2$!t-$2~!s+$_i3:!uR%!sN%:p!uX,|!s+$z!s+$yi3;!sN%!tT%;!s<$oi3<5Hoff!u5%<!uq&7!%GY%!uV$!#xX%7KO2S9j!#wo+!#~o$9kO6S9l!#fg0q!sn&!#fg,DO2S9mQ27g02\PS9n!#wW;N!#wW%@!$#8;@!$/=21!#Fs$oQ7|!~/%7}Q9mO!%Si'!%OK+7TQ!%-p02;!#L\$pO2S9q!sL$!u4$9o!%Pa,!#hk%9r!#35'9r!%R]$9s!t7/PQ1q!#gI%!uz+9mQ5!&4h%!s4%!tN2<!tN%t!#j#19u!t:,u!t:&v!t:'+01!$PZ$?!sW$!#ii$9w!%Nk-2E!t73=!t7%xO2S9y!%Nn12!%Nn02Pp+02FO2S9z!sm3>!sm%{!#Qf$|!#}^%Q!#}^/GO3S9}!su,Qf1!uU+M!#Rk$8O4S9~!$~[1f3!tK+SO3!ta$!sg%!$wV/S:0!$x<1f4!t4$p!#[_$!$x6+2T!s^11!%1_2iQ23f5p+02Rp!#[U$!$p++2!&y^$:!%M8'S:3!{A3Up!$0%%:4!xT/:4!vT3CO2S:5O2S:6O2S:7!v'&Q!xZ$:8!xZ+:8!xZ%:9Q:4O2O2i3=3HmcpB113=i3>3Hpw!s3$>i3?5Hcon!sB%?i3@2WI!s2$@!t~$!%Q{&::!xX0OQ9y!tw%7UQ9x!x5$:;!x5&P!x50FO3!y%-!yn&FQ!xj$!x='L!x=,:<!x=2!sX&H!v'3@!yY$:=O2S:>p!$-F&R!x`0R!x$1?!x`2!t%&I!t%3AO2S:@O2S:!s0$!s:$!yf0!y-%!yf2C!y-7!t1&J!t13BO2S:DO2S:EO2S:Fp!z93!yT%!z9/MS:G!%UqE2V!z0%H!|=$!%U<+S:I!%U?92Wf!%U?02R!$5$$!sE'!tX'1!tZ/J!x\&W!x\0MO3S:K!x_,W!uw&M!uw3E!x,%L!xt&!%UC$!xq&M!|03Xp+02NO2S:N!|00N!s|3F!s|%OO2S:PQ27f!$-t$:Q!|&,Q!|&&RQ:N!#6r$!{S+T!s+$!%Ut&:S!w$5:2!%Uh$!%UL+S:T!vu5:H!%UO-!}W$1S:U!vp+Vp!yU&!tk$V!sr,W!vs&V!vs0LO3S:X!v,,V!vs&L!uu3D!uu%Y!s,%Z!vJ%!vr%[!#IQ/!#_{%2Q4b!#bP,bQ4f!#`J'!#`>+S:\!#`<2lQ1@f!t3$]f1!#_U,:^!%?hC!#OB9k!#OE:4O6S:_O7S:`!#Nv'!#ZLV!$+2+BO3S:a!%Nf24|!$0s60O3S:bO3O3S:c!sa&d!#Q}&!u$:5O6S:e!#\i$!#O\In!#N=6DQ2:!w'%f!{w+f1!#|~$:g!{j%f1!xr/f2!xh%hO2S:i!sP&jO2f4!#KP,!#Jc0!#J#%f!#F/,:P!s`&k!#Ew$:NO2!$'t%FQ5?O2S:l!s3%:Np+02>O!#Gd$^!}m3!sY$MO2S:!#@M$S:n!t1'mQ:LO2S:o!s?&p!}W,p!}W&qQ:mO!%@$&3@!v@$!%@-+2P!#<a$7p+026f3O9!sM$=!s+$>!s+$?!s_-Sp!$A%&4frf2fpflfkO;!sB$!%I_02!%I_$S:r!#A@%9yQ::Q:;Q:<Q:?Q:CQ!#7-+2Q!#3+:2O2Q!%IR+S:s!#3+82Q!~u$!~b/t!~b+!~R%:ZQ5h!}~+u!y:0!}P-!}1E!|Ob!|A/:cQ5eO3S:v!{r'!{Wf!{M+!{C%:i!$+b$:w!{#V!s`%x!{#-!zrA!zX%:o!w1$S:y!zM,y!zM&z!zM~!zM5!%H$9!|o+7TQ27Q9nQ7^!#L#$Q1[Q9q!$1>/:{!u<,{!u<&|Q7T!u<$Q7IfpO6Q9jQ9kO6O:Q43Q7VQ7X!wT$Y!{H$!#@X'p+02OQ7RO2!s;+!$MI-O!$MI/Pp!#=D$!#Cc-O!$MF,!%n@$3S:}!wv&9z!$JW$!&&V$2O2S:~O2S;0f0O4i3A1l!vY$A!tb$>Q5MQ1>g02^7S;1Q7Q!vj$!#V0$!$R@&!$Nt&O1!s7'Q7QO2n!vr%0020!vl$>!u<&:}Q;0!u]&Pf0O2S;2O4i3B1m!tH$Bg02_^f1p!$V|%!$v8%@!s8'3S;3Q2XQ;3O!$vW,@f!tb$>O3S;4!sE$4!vV2P!vV0!u?$O!#LR0!vV/!&7y$;5O!%[w&!s]-GO2!vb/3O2S;6!#Du'Q!vR%Q;1!#>x%G!sh$\Q;6O2S;7O2S;8!tL&p!#SD$=!t`/!ve+QQ;8!ve3O2!$|]+!#N:$?O3S;9!#S6$p+02!#:m$!$Sl0S!uq0Tp+02R!uq+P!z~$;:!ut/O!ut%;O3S;<!uw0!sc$JO2S;=!uz$S;>!$XD-T!us3J!$Ss$;?!tC&!uO%!uW%!tW'S;@O1S;A!s='Q;?!un7i3C3Hk'pB113Ci3D2k'!yG$!&|I+!uv$!#<-'@!&xH&6y!${8$2QQ1=!v7&!uM%;>!x2%p!#JD%;!s'$C!uC4!$n1$RO2Q!tt,f0!ts7pB0122Q3rQ5MQ5NQ5M!t?,!t#3f0Q;AQ;@!sl:b!#XS+!#SZ%p+02IO2S;DQ:AO2S;E!sF$!s+%[!s%&;=!#?8$;FQ:D!xT3G!#Xr-!s:&HO!$t;$P!$=w%O!$=w1O!sM%I!#Aa&!$#D'!#F#1!#Eu$l!zX$O2S;J!#}F-!#D\E!#;3$aQ:bO3S;KQ51O3!#o<+:c!$ND$!#o<&!#lQJ!u+,!vF1f0!vE$!#CR%!uX$LO2!%#r&!&+Z,;LO2S;M!sB%!#>x%!#g@/!vn+QO1p+02CQ:4O!#c>$^!#`B$!x-/QO2S;Nfv!&6t'!x#,D!t`%:@!w|+O!#9d&;N!wS1OO3!{=$@Q;GQ1@!~L0TQ2!$\B$!~,+P!~,%P!#4{':4!#4o,p!#X<%;!ti$R!#YB&p+02R!{S&!s3$SO2S;SO1!z_+P!tQ$!#R?2TQ;@O2S;!~<$P!#NW+!#3Z%UO3S;V!#:x7!&|V&!tr+!v,%5!v,+!&|c&!u@$;Rf0!tW%3Ag02`>!$Zp%SQ;CQ!tL0!$G/$!s7&lQ;@O!'OD-Q;S!s61!ui%V!t`$!t=$!sB4W!v2$!sB9X!sc$!sB9Y!sc$!sB9Z!sc$!sB9[!sc$!sB9\!sc$!sB9]!sc$!sB9!xe$\!sB9_!sc$!sB9`!sc$!sB9!#k>&!sB7b!sc$!sB9c!sc$!sB9d!sc$!sB9e!sc$!sB9f!sc$!sB9g!sc$!sB9h!sc$!sB9!{F$g!sB9!#p<&!sB7!{f$i!sB1m!sB&l!sc$!sB%!sV'm!s[$O2O!'Pm$!'VL-!s7$!'VE-!s7$!'V>-!s7$!'V7-!s7$!'V0-!s7$!'V%-!s7$:!&3}+!'T<$;!s7,:!s7$<!s7,;!s7$!'Ue-!s7$!'U^-!s7$!'UW-!s7$!'UP-!s7$!'UJ-!s7$!'UD-!s7$!'U>-!s7$!'U8-!s7$!'U2-!s7$!'U+-!s7$!'T~-!s7$!'Tx-!s7$!'Tr-!s7$!'Tl-!s7$!'Tg-!s7$!&7O2S;WQ;U!#R$%:F!#?S'p!#5l$!#6X'!xT&Uf!%d:$!#6K$O!$T%%:EO2!#8h,\Q;BO2Q:E!#8?'!s<&QO2!#8G'!s|%!#C,-Vp!$Ya$S;X!#881DO2!#C4'V!tX&!#]z'!t`&!#8/'f:p!$|C$!#>25lQ1@!#c}$!#\sW!$0CB4}Q4|!$0C&;Y!$5gC!$,L0S;!$1l+;Z!#S2B!vu$DQ1VQ1Wf0!$#M'DQ!'Gr&5?O2S;[O2S;\!#Ry-!#DF$Dp!#rt$!#RC&!#Ed,C!#Ed'C!#Ed%eO2Q:6f0O!#{\$_p!#o1&9O!x$$7!#:>$3x!$\8$ahQ;WO1O2Q8bO;!#IL4;GO1Q;;O3Q;CQ;VO4e!#<u+A!#H=$6!sx$O6Q;:!tE,Q;1p!#K;&QO2g02cJ!s2%1O6Q!#kM$8O6pB013Cf4f0f3!%t;%k!#?B$XQ;9O1g02e;S;]Q5M!#Ij+HQ7wO2S;!z-$PO2S;_g02eWS;`!|''>!#n7%!s]/!#m1/f5O2O2S;aO2S;bf0O2Q;`!#F#%O!#H,/!&-G%2f7S;cf0g02fUS;d!{r$!$&7,IO3S;eQ!sw%fQ1[Q;e!#Gl%g!x]$!t,+b!#D^&D!tp'd!$`2$!sI$!$X['f2f1O3O1S;h!y%%!s@,1f0!&hl$!se'2!|7$!t0%1000S;iQ;h!sF,3f2!sF0g02g2!tC%f0!#WE'0012!s-%!$3:$!$a^&;j!u$&;i!zU$p!s+$RS;kf0Q;fQ;gQ!$db1O!#yw$;l!s902O3S;mO!$db3OO!$db%;n!s>45dO3S;oO2S;pQ87Q;lQ;mQ;nQ;o!$baEO!sp-!$cb-!#Fd%q!$cb%!$cWI!st/;q!$cW%!$cL'24O4S;rQ;p!#LV%PO!#LV0!#L}%sQ8>!yP0KO3S;tQ2QfLO3S;uQ!$cU:!sE$v!$0N$;w!$a+';xQ8DQ8GQ8KQ8M!$`B+!$\]';y!sv'!s>'!$`E-8a!$4H0S;zQ!$`1'!$\5+!$_s0bO!$_s+!$],+!$[l&O2!s|$!z+'Q!$_i'!sG'Q!$_^7c!u#+{O2Q1WQ;{!su&!sn'\!sP2Q!$_N7d!sn+!$+'%;|!$Zf3!sP1!$_I5eO!$_I3Q!$_D'eO!$_D;f!tK+}!s8,!sh,bQ!$_:'!sP,~eQ;~Q8U!$[j+!w4'8l!w,0!$[J%O2Q8m!$^j1l!vw+8u!vM,!$Z}%!$^7>XO3S<0!tX%<1!vO%<1!vO4!sI&!$^7;YO3S<2!vQ7!s<'!$^7:ZO3S<!&;j%<4Q<3!vL2!sB+5eQ<5Q!$]g=[O3S<6!sT&7!yZ%<7!vQ+!$]]6n!wK'<8!sV&8!sV&!$]W%zQ90Q8}Q8FQ!#U@+!%&p-hQ!&Ly7g!$Z/,!#sz$<9!%%m1!%%o:!#w$$f2Q4mO4f1Q!#X80!$SG9!$V<V!$Q=$!$|U&O6S<!&8?C!$J},!tAW:c!#Yh+4|Q7oO3S<;!tO+!$GDV!w]0!#;f&2O3Q!$Ec'<<!$CX%4O2S<!$,g&!%7B$!#>P,3O2S<>O2S<!%j3$f2!#?N$<@!ss-!s+2!$Bc7f0!ys%23!#ZO$YfM!ze0aO3S<A!%a$$W!#Ag%!#Zh$!$<N$!$?4%!s+$~p!$?$$!$p1'1[Q<6!u-0G!#Gz$!s@5p!#YK$!s$$3O1e!sq$!$>/$!$=q$!$>S$!$>}%!s+$!$>}$!$@E$!$=m$!$?U$!$>_/p!$>U>o!sD$<!#]7%_Q!#?j%cQ5NQ!#Al4HO3S<B!w-&C!u9$BQ:=O2S<D!#Al'eg02gSS<E!$&#/!sa$FQ<FO2g02h0S<GQ<F!&$/&!tB%!sY-g02hRS<H!s4%Q<FQ<CO4S<IO3!sJ+Q!sE0DO4S<JO3O2Q;d!u++Q!sX%!s4+!sG$!tw'!tH'1Q;^Q:>!s='p!#pW&7!&;I$!sK%`Q;_!#N4$!s4%!#fI-!#gb,f6O2S<KO2S<L!#f^6!#My$T!$3c-1\Q<K!xg%S<M!#f};!%9['RQ!#aX'!%=K$!{l$N!t<&S!t1&S!#Gn'2?!t''OQ;O!#a>+NO1O1S<Pf8f5!}G&!#O=2!$,'[!#NaI0!#Na+<Q!#4Y'<Q!#3^HQ!#Hh+!#Nj$f1O!#Ni0!$&t$!~^5f0Q1Xf6f5!#ep&O2!#ie,;IQ7uQ!%/P,C!%/P$;t!#9}%]O1Q:!%Xi&!#bj&!$>Q-SO2f1fLfxp!',m&!s=$;!%/O&!}2%!%/D5;:!%-~+<RQ!%-k+Q!#F&2;sQ;uQ!#D|2NQ8PQ8QQ!$~L-!#CM'!#E,-b!#E,0;|O2S<S!#6--!#E,+c!#E,9d!#E,7d!#E,+;|!#E,6d!#E,?!#C3&S<T!#=y%T!su&!#A^+!#C]2!#Ae,;}!#Ds%}!#Ds9f!#Ds<g!#Ds>g!#Ds<h!sA'!s5+!#Dp7!sM'S<UeQ<UQ8U!#Cw+!vw'<0!vp0!#CM%O2Q<1!vi1!#Cg'!vb1!#CD%S<V!v[&V!v[4!#Cg'!vT-<4!#Dx%4!#Dx43!vM5!#C<%!#Dh26!v?6!#94,\O3S<W!sJ%<W!#De2!s?%S<XeQ<X!#De>]O3S<Y!sT&Z!u]&Z!vF'!#De620!w@+!%+Q%<!%+Q&!#De'8{Q!$z[-~Q90Q!$z7R!$uq@lQ1@f7O2S<\!$u_-S<]!$ub+!s+$9Bf9!$tx,!$uj,!$ug4!s{$8O2S<^!$uU-S<_!$uX+!s{%Ef:!s{-!$u`1S<`!$ucX!$riK!$te@9!$-$$3S<aQ!$tO/S<b!$i@C!tga!$tR>2!tg-cQ!$tI/S<d!#H%+!$gNc!s+$!'gb$s!s+$t!s+$u!s+$v!s+$!$fs%!s+$xQ!$a30^!$a37fO3S<!%1]&!$a0&!'Ue'!$a05!sB,VQ!s_'!$a,'8O1O1!s=$!sR,6p+030!t:%2!tW$!#;U%l!sD1n!$a,'ep!&?=&Vp!&9t&Xp!&5P&h!}c$p+02V!$a,&!s+$y!#F0,!#H7$!#HI<1!$9A&!#<}$!#r;&!tg&!'A;$!$`K+p!#H3~!#H3&!u5$!$_X&!s2$!$_O&;O!$_O4<PO2S<f!$_O+!#C-%gO6!$_L8<L!$9G%!#EE&<MO!%l/$2S<hQ;:!#8&%RQ<LO!$^R2!$+c%!sr$<hQ;H!#>f%[Q;H!tj%!s[-PQ1q!#`b%!tL+1[Q;FQ5VO2S<iQ27!+CN:!%mX$!s$2S<jO!$Oy&;=!#oT$!#_e-<k!t]+<k!t]&i!t]$!%u+$!#c5&P!'-'32KQ:6O2S<l!$^%2V!$TS$[Q;XQ:!&;;$!$Rm&!$R]/!$]J,SO!$R@&!$]G7Vp!#YH$!$We,Y!$V_-!$]D7Wp!#YC$!$W<,Z!s[0!$]A;Xp!#Y3$!$Vk,[f0O2S<m!sc&M!we0!uI+[p!$,H%<n!$-l-!$aO$<oQ!wS-<nQ!#QQ1I!sL%p!v3+W!wh%q!wh,q!wh&o!#?$%13=!s+$>!s+$?p!$]24<r!wa0UQ<lO2Q:7O3S<s!$Gs4!tG%R!wT+S<t!$\a8NQ:!$;V%!$p'%!wb/X!w,/S<u!$\I8O!uw3!#Tg%p!x_3!x&%!x_0S<v!$\@=P!t$3H!t$,!y+0!xJ%!y+/MS<w!$\7F\!x~%x!$\71!$\4:]f!$\41!+&&%!sE'!tU'!$\4,!wc&]!#U;/S!$ag-]!ue&S!ue3K!y`%yO2O!$\-1!zu9^p!$0J$S<z!zu/!$a|$<{!zu0!$h}3L!vz%!$\?+<|!zo,|!zo&{O!$\<><}!w,5<m!$\<2!vz5<x!$\9/W!#5G$~!vu+\p!yN&1O2S=0!vx2\!vx0RO3S=!'Bs+2\!v{&R!uf3J!uf%O2S=2!$\3+Q8>!%G<$fTO3S=3!#mf,j!#nX'=4!#nX8!#K~'=5!#H#&!#LV'2Q8?Q8!%\G/S=6!#PI+i!sb+7!#PL2j!#PL7!%E?&O2Q8w!#La+S=8!#PO+!%Ec'=9!#PR8k!sG+:!#If$=:!s{&!st';!#PU+!sS,<!#n_8l!sG+=!yQ%==!#M</S=>!#Pm+!sS,?!#Pp5mO!#Pp3S=@!#Ps+!sF'S=A!sd,<8!sD&n!#Pg+S=B!#Pj/!#j7'=CeS=DQ=CQ8UQ!#M=&=E!%Nf8^O3S=F!wL0=F!wE'2V!s3'S=G!wP/HQ8Y!sA,I!%No>_O3S=!'m+%=K!wR&K!wR2LQ8\Q!sL+M!wK09i!w9%9i!w92NQ8_!%$,'=O!#QU0A!w'5PQ8`!s?'S=Q!#Q[;bO3S=!'l&%=SQ=R!si,T!w8&!sE+UeS=VQ=U!#Qd>c!&K?%S=W!uu&!#RG$O2S=X!#Qd86!x:+Y!sY&Y!sY+Z!#oNF!$gC5e!$gC%S=[!#od'92Q4aQ!s7%!%Ho,=\!$HX7!#PZ$m!'<=/=]O4S=!#aZC!#nfD!%nn,!$gG\;KQ5DO3S=_!$^++<;!$fx$=`!$Ia&!soF=`!'#V';K!#c$'!#oTc<<Q<=!#;%1f2!#:q$<>O2S=a!'8Y$=bQ1[Q<!%eV%=c!#:O'=c!#L%$=aO!#c]-!#oCF;!#oC$afU!#NW%3p!$?+$fQp+01_O6S=d!uC$!#oBB!#=:7m!{R%2S=e!#=:-O!zt%f!uN&!$ip%Q=e!#:U2!'r\&=h!uk&i!uk,i!uk&fO2!#Np~!#Np%!uV9]p!$Ky%=j!uV/!'7u$=kQ<jO2S=l!uV'jQ<yO2S=!$j[%=n!uD,n!#?Z$=kO!$bp<V!#I_$=p+02<!$bpH!s'$:fxf8fvfrfq!$j?8P!'4x-<lQ<rQ<sQ<tQ<uQ<vQ!#E3+2Q!#A+:2!$j</!#A+82Q<~O3Q!#@b5!#@R$=2!$j6+Q=3Q!#?`1=5Q=6Q=7Q=8Q=9Q=;Q=<Q=>Q=?Q=@Q=AQ=BQ!#;&$=EQ=HQ=IQ=LQ=MQ=NQ=OQ=PQ=QQ=TQ!#7C'!#6h$!#6;B!#5O,!#5&~!#5&I!#4t2eO3S=o!#4tNo!#4t~!|3$!#4W'5dO2S=!$rh+=p!#4WRQ!#4+O!#3P$=h!tG&!#Q:+=q!#33~!#33:!~W%=m!$nA$=!%85+=r!~L~!~L:!$n>B<N!#MH';E!$;h/=!&X-+=s!#M1%NO2S=tO2e!sg0!#\^$<O!#\T$Q!s_$!sL%!$\{%<fQ<gO6O:Q;1Q;bp!#Vw$!$D_+i3E3NEk!uN$Ef0O1i3F1s!u1$13F!u1%12k1112K!wC$FQ7Rg02i2S=u!u$$p!&<G'Q7QO4O6Q7SfkQ7RO1!$E?&!s+$DQ!&6\-WQ7@!&6\%1Q7{Q!%?`:!%<Y$7>O2S=v!$qf&@O1O1S=wO2S=x!%>j-=vO!#_>2!%>J-=xQ!%>9&9s!sS/!%>-6!t=%7?O1S=yO2Q!%=_&9v!s`'+01nQ!%=D'!%<z$9|Q9~Q:0Q:1Q!%9]-!$^8$!u>%zQ!sw$!%8|&:9Q=zO!#ZHJ={!$|691Q1?Q:IQ:JQ:!#\f0:N!tG&|!tG&Q!tG&RQ=|O!#Sx>=}Q:TQ:WQ!%-z1!${zO!$$$9:_!$5}C!$Oc-S=~O7S>0!#7rB:e!#7:F:dQ!'S}04|!%VR%7>O2O3S>1!#7P,!%,Zaf2Q;[O2S>2Q1qf4!w_&:j!'P='1!wf%>3!#7K/!$}:@=|!&%y$>4Q:!#es&Up!%Ct%>5p!%,3@!%+n$!tD%6!y+$S>7Q!%+q&:qQ>6O!%+f~!%+f0!%+V-!{F<2Q=}Q:sQ:tQ!%'H^!yXlv!yX+!yBm!y82w!y8%!y-M>4Q:xO2Q!xnA>7Q!%&|&:z!xX~!xX5!%&qCWQ=wO2Q!%&U&:|Q7WO!%&J7O4O!#>|$@!&QF+Jp+!&U&%LO3S>8!&N@-fi!s4-1O6Q26Q>8p!$xp$fm!s/%1O6Q6JQ>8!$Z&%KQ25Q7]O1Q7ZO!&e,+>O4ei3G2PD!us$Gi3H2SL!s2$H!$U5$n2!uQ%000121!$U3,_i3I2H!s^%I!sR?212N!sX$ifaf1f5O!wJ$4!#=P&3!%bM$~f0O1p!#AW%!w+'!s0%n2002!&j$$!w7$1!&f$+!&n=-71!&g\-!#A2$p!%#g$!u{&>!%#M/?!sM$O2S>9!#@B%;O!%&C1:O1O1S>:!vP%5f^!&Q=+012QQ6z!tH$!+-j$!t`$7!sh$p!#Ci'2i!sQ$c!s+$d!s+$!&l0$f!s+$!+1}$h!v=&Uf0fSfIfEfAf=f9f3O!z^$!$]h+6hO1g02jf!&z#+UO3S>;!&tn/kO3S><!%,Q+HQ>;Q><O3S>=Q2XQ>=O1S>>!sG/!su+VO3S>?Q6qO3S>@!sT$@O1S>AQ1q!$Dr&!sU-W!$A3,!#bL$3S>BO3S>CO1S>DQ1DQ>C!{},!#]^&fWO3S>E!#_;$6!#F\+6!+]q%>EO!#Tl$>FO2f0Q>Cg02kF!tP6XO3S>G!tS0nO3S>HO3S>IO1S>J!tS$I!tS6!sb$!#ar$Q!&w0,6!$5Y%>!#mm$>LO2S>MQ43Q>IQ>Lf!'+<&>KQ6sO3S>Nf4g02k`S>!$C\&!zW,!'#\::!&z;+!#fc$!&uP&!zw$9Q1Z!%Bl0p+01i!t^%PO!'$3I2O!'Ce%!&w\&RQ2Gp+01DO!&zg2=f!'di%!#f{$EO1Q6kO!&zW+6mO2S>QQ1TQ6C!$'I'1!&XI$2Q6IQ1TQ3qp!+1B$!so,!',O/7O3S>RO2O2!tJ0Bp!%/=&!}Q'B!'Aq&!#Zo-0!ut%S!#|N,CQ6PQ73Q27!%aI&4O2O1O4!y?'=fdf:!$cq&!yM/eO3Q6!%l^'Q35Q6V!wG'fgf=O3i3J2E!#E#$Ji3K1E!s1$Ki3L3NEa!s3$L!#FT-i3M3LR!s?%Mi3N3Sa!sF%Ni3O3Sa1!s3$Oi3P3Sa0!s3$Pi3Q2C!sY%Qi3R3Hr!s3%Ri3S2Eg!s2$S!t,$!vx$o!ytC!$KF'f1f0O4S>T!z+&!,AO$6|!yz/<Q1Z!sW,2f1O4S>U!z23l!w<%V!z2J!sw,3f2O4S>W!zB+?!zB1GO2S>X!zE2!sf-4f3O4S>Y!zU/H!yd-Q>YO3S>ZO!'&<4!sk,5f4O4O3S>[!~<+!sK56f5!sK%\!~V%!{D+!&eb$!'&M5!sb,7f6!sb%]!#m7+!{q,L!{q/L!u3/!sg+8f7O4S>^!$Ol%!t9%7C!{r,E!sR,9f8O4S>_!|&5!'C=%!|#+F!wW6:f9O4S>`!#|@-Fp!$vp$!#;G%B!ue$!|\+!#;N'A!v#%!|h1g!t%,;f:O4S>a!|x7h!$R~6f<f;O4!$]X$!}7%C!v:6=f<!sK&!#6WMK!'1l,j!ztB!'7$'L!'1\,d!#5s3M!'7$,eO1Q!'6s%!'6[$!'6C'g!#5b&D!xo%fi!xl'!s0$!'6@%!v]+7!u^,FfE!u^$!vZ'6N!vP6GfF!vP06R!vP6HfG!sK-=f:!sA,IfHO4S>!#e>%3J!#4}$!#4v+2c!s+$!+4P$e!s+$f!s+$g!s+$h!s+$ifj!wOCQ!#3{'N!wP-m!#3FJ>U!#37'O!w[-g!w[4PQ>W!w\+h!~w0W!|[$!~t'>!'z[&[Q>[!~@-fj!~=3!~_'!'5T,l!x2+lO1Q>]!x20Q>^Q>b!{[6Q>_!{\8JfI!x20!u%,`!$[Z/!sV'KfJ!sV%g02l@S>c!{o+O2S>dQ>a!sR,Lf:O4!s5/KO4S>eQ72!t/$d!#yj%>fQ>dQ>ff0f;O1i3T2f0pB013T!~,-O3S>!~=-LO3S>hQ>cQ>fQ>g!s%$h!t#$HQ>f!t#'i!sD$if0f<!#I0$!sy-O2S>jQ>jQ3xQ>iQ>jO2O6!sh+Q>jf;fLf1O6O6!s>&@!tu$hf:fKf0!s<$!w9&aQ>eO3!#OL$J!s+$K!s+$L!#H7Li3U2z!ul%!#[f$J!#L-$i3V1p!#ah%V01012112K12Pfhf^fZfVfRfNfHf!${@$:!tQ9!#PP'B013M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#^N$!'sb$!sD$2K!#Me'!tX4p!'M{&^f|fxftfpflf]f\f[f4!s\$=!wB&JQ2XQ>NO1S>keQ>k!&S8-fYO3S>!$rO&!$'M2fZO3S>mQ!$'J->!'D`$!$'J$!s3+!$$W&Q8Y!s;'!$'A0!$$/%2!$$/&!sU'\!,5^&!$/E0d!}_%!,1r$!sU-_!,2N'!$sC6f]O3S>n!}q,!s]'`Q!s<'!$&y+gQ2f!sH,X!,0W'1@Q2l!t#$U!#?R-!v?1N!#F],!$3'1!+fj&!v@%!s:1S>oO!$\c5!+gE'!$377J!sc+pO2S>qQ1WQ>p!vf5!sS0!$348K!sq+!#N#%>r!$\x9!sP'!$3-5!+gJ/!w$,!sC2!$\x4!+g9'!s5+!wE0!sJ1!s_/N!s;-!&[41=!$/$%!$3I8>O3S>s!z}1s!wc-!s3+!z}0s!wR9!s~-?O3S>!'G{%>u!{@%>u!wX4!sI&!${x>@O3S>!%&f%>w!wZ&w!wZ4!sI&!${x;AO3S>x!w\7!s<'!$3Y:BO3S>y!sJ%>y!wW/!s<'!sZ5C!w;'1@f5Q8qO!+j1$!%9I%!u|%f=!s?,TQ1Uf8O2S>zQ1Wf!${\'E!sI2!%Wv$f@!wh'8!#Dp3qO3S>{Q9}!#;~&g02l^S>|Q>{O1S>}Q>|Q9}O1S>~O3S?0Q88!sa%!sp%O1Q>!'Iq$@O1!s?$HQ!&n|'>|f1!sG$f!&n|+H!&n|'m<!&n|&pB!%4?,?1Q>{Q>}!%22%>}O2Q9}Q>~!s7'~O2O<fIO4Q?0!%4J2N!%4J$?2!s902O3S?!&r-5NO!%4J%?4!s>45dO3S?5O2S?6Q87Q?2Q?3Q?4Q?5!%3TEN!sp-!%4J-NO1O2S?7!%4JP!st/?7!%4J33O4Q?6!$o8/g02m]S?8!xW,tO3S?9O!%4d&>|Q?9O1O2Q!sK-p!%4_%?:!sN0:!$D$$!$'y+f1Q8|O1!$&p2!s%%!$9d+!&\[$>!&^N3!',h,7f!&\7'!sX,=!sa4!'-B-aO!&_$4a!&^m$?;!$;<$?<!{T$!tXE!'/9'f!s~/!tX?b!ta-]!sX+!t?'!%+kB!s+$=]f6!s1&7h!$eq0!$gA14p!sE/!sQ2!%}d,!$fK~!%,a'!$db74AO2O3Q9X!&[l~!&[l0!&Wf-<cQ9N!tIN!%/<V!t>%!$zZ+6!uVD!$j7?N!&Uw/!sraX!&Vk0?=!$B5e4|Q57O3S?>!'6C/!saG50!sa&?!%N?/!&S8&!$jTbQ!#3r4!&Pn'2!#?y'f6O2S?@f3!#?j,!sM1?@!,oc$!sC&!s@&f3!%2g,!s;&6Q1UO3S?AQ?A!#iY'f!,BN$!+'=$!s7$!$u_$!%K;$!sf%!s+>!$5e7!s+$!&O@%f0f=fKfJf<!#>a/PO3S?B!#Hg+zO3S?CfBfPfQf^!#C[$!$hB$^i3W7__sat1!#rc$Wi3X!s7&!$5U$X!s='Y5cstr!$60$Yi3Z!s5$!$6#$Z!sr$!$i6%i3[2E!s>%[!#s^&!&K\$\3H1!sf%\i3]2!sr&]i3^2q!s2%^i3_3H1!#w,$_i3`3H1!$7>$`i3a3H1!$7Q$a!sk%!s+$1i3b2!tV&b!tV$!sD%!$7{?2N!s+$`!s8$!$8/AO4!#?[$3Kf0O1Q>Dg02n@Q>JQ>Mf0O3i3c2NE!sH$c!#z0'!$4X:1qQ>>Q1DQ>=!#on5!yW$!,CZ&!x>,1kO3S?E!yZ'Q?!#qf%?DO!$Zp%g02nZp+0!+FF&!#ve$!s0$6!#vt'5!#vt/!s'$4O2S?!'Pw&!+jx$?GO!#vw,!$kQ$?HO3fVfUfW!|Z$!&#,$!%}I%!%S]$fX!%v}$?I!tB%2S?J!tB%!%39$8!s=&!%yj'8Q?I!%}Q61E!%4~$7!#q5+Y!}f$\Q:~O2O2S?KO2S?L!w[&BQ!%Uj$?JQ!%UK'1Zp!&L5$!#j`0f!se%MO2S?N!%Um/?Kf!%UN11q!xO%Q!%986fYO3S?O!#uB/oO3S?P!%8p$1[Q>lQ:hO2Q1[Q6t!tW3g!tW%!#Lj$!tE%f!#]c'HQ?OQ?!}x$RO1!%W#%!%8c$!tZ'f0!%</&PQ7w!t4&xQ>P!s~%S!%Vb03x!sh%O2!u:0ZO3S?T!#CU/0O3S?UO2S?Vg030X!t?&?V!%W6/HQ2K!s]01O3S?WO3!-J]&!u@-TQ?!{:$XO!%WJ&<EQ2KQ?WO2S?Y!%W//313!sW&2f0O4!$=@%!|a$Q1DQ?R!|?,!#Y%&6t!{z%6uQ>l!vl&1DQ?X!sQ-!#X]%6w!|M+!'pj%S?ZQ>m!sZ%!xS'?YQ!v]+!#yU%HQ2b!ue02O3S?[O!$<8,!#X+&!#7%-3O3S?\!}i,!#cX%>n!t?$3rQ!#Mo,!}@%3S?]!s6$!z0,f0!sJ05O3S?^!yz+2j!yo/!,xl&S?_Q1!%B:0!s^$`!zD3!uq$S?aO2S?bO2S?c!yN/KQ!%^93!z8%!sM1bQ;jQ;kf0Q?_Q?b!#PC,hQ?!'nz&@Q>|Q2hO1S?dQ>|Q?^O1S?eO3S?f!#P1??1!sn$!'>'&?dO2Q?^Q?e!s7'eO2O<f2O4Q?f!#OE2<!#OE%g!s90!x+$h!#OE4<O!#OE&i!s>4!#OE$jO2S?kQ87Q?gQ?hQ?iQ?j!#NOE<!sp-!#OE-!'tX$?l!#OEP!st/?l!#OE21aO4Q?k!#OE%=O!%\f0!,Rm$?m!#O,-fbO3S?n!#O&/n!#OR69O3S?o!sN0o!#OR$!%][0:O3S?pQ2Qp+01@O3!%][;;!#Wn%!#Y`+!$mx6!,Cx+!sj%!s;'O!'>n6Q!#_G&?q!#B<0!ts/fhO3S?r!$oX%!sl03C!t`2U!s9'!#]x+3!'ps$!#]h&!,YT%O2Q3F!#]`0!,Z;&!#]`-3LO2Q1WQ3L!t72\!,X0&!#]E:flO3S?!'6b%?!#5N%?t!#]B3!sI&!#]B/!,Va&!#]20!s<'!sP+3SQ3!$iJ'!$iG%!,Vj&?ueQ?u!#ek+WO!#ek8X!#ek7XO!#ek4!s:,O!#eh3!sB'!#eh8Y!xT+v!vl%?v!vl4!sP1!#ee8Z!sn+!#8j%?w!#ee9!sP'!#ee5[O!#ee=[O!#ee;!'G-'!s5+!w@2!sM1S?xeQ?xQ8UQ;t!w@2;v!w90!%g?%O2Q;w!v{1!s@&!#e2>MO3S?!#bY$S?z!v}&z!v}4!sI&!#e2>NO3S?!%f5$S?!$Rn%?!%eU4!sI&!#e2;OO3S?}!w%7!s<'!vz/?!+Sb%?B!vl2!s?&S?~eQ?~!$qL2!'EH%S@0!uh%@!%GB'!$q<$<SQ1WQ;|!s<&fB!'@]$@1!vf8f}O3S@!%GT%@3!sy&!#5C&f3!'?i%I!'?i/@4Q90fJ!'?]$@5!#^m5!%b62!,/u&7bO!'?='eQ<9O!'e,+!#]j0!'>:-!tj%6!$r\%!s?$@6!%b~%!t264!t2-!s:'9=O3Q4g!t=+!#]j@!,0P,!%c\%3Q4p!';1F!&[b<=~!#XcD!#X'V!#Wu%1!#WuG!,/3%!#Wg+!#ZE_!'1;$9I!#[9I!+vt,!%e[b51Q5E!#^]+6!#Y|`Q!z{2;\!#Xb+!#5$$!$@6$TQ5R!%YQ&W!'cA&@7Q1DQ7vQ1Wf6!&%['!~B$1[f4Q;aO2!#YB$!#F~-7O2O2S@8!#bC$!%e|8!#YSI!$uq&1j!$uq$PQ<0f[Q4DfZ!+E8$Np+02HO!#U~$!$hf$!%Bn$!$f{$!$hf/!s+$a!%f6/!#30'{O3S@9!u=0TO!#L6%[Q8eQ<pO!%f1$i3d3H!#ZB%di3e3H!#Z>%!$i?$!$hU$!#Wv$!#Xl/!s+$!%EV~B213Y!s+$!#[L/!s+$[!ul,?_Q?b!u@$O!%g7=fQ@!+_R&!#8R,4O3S@:Q>!,n0%!%e8%<EQ?]Q?]O2Q<GQ?]!$SI$ef1O6i3f2PGpB013f!#ZY%!$R601!$Rb2!#ZW%!sD'!$Ua/!#UX5!$/v'Q>GQ1[Q>KQ;MO2O4S@;!%gm7>HQ!$KW$?!sM&<!%gu3!s`%!s4+<!%gu8?IQ?N!%gu-6p+01]!%gu0?J!%gu11E!#ZN'!&2h$7!#YW%!+1\%!#Z6+:Q1ZfZQ;!|\&=!#Z@1@=!#VV-1>Q?LO2!#Y9$!s}$!$l7-Q7=!#\|%6p!+;r%28O3Q?IO2Q!$kq$8!sD,Q?IO4O6i3g3Hk!$22$gi3h2!s2&hg03!+<g$!sU'GQ?HfVfUp+01SfT!#Lb%2!#Lb12O!'{RJ!'{G'!'QL+bO3S@!'QL,!'zTB!'z&D!'yUD!'wUD!'w$D!'ya,!'t7b!s+$!%VC$nS@?!'t#<EQ!,P0$[f4Q<!':n$@7Q>zQ!'rzg@@!%jP&1f!%jP$6s!#7J%@O!%j>&8p!+J{%@A!sO%!xq%4!sG026O2S@Bf1f[fcfsfwp+01^!%j\C!#df'!sy$!&OP+!%D$$@C!%jz+@D!%jz-!#W;$>AQ1DQ>@!#fr5VO3S@!#fO%!#5K,1lO3S@FO!#\/&@!+po%@!&{i$@GO2S@HO2Q!$Zm+@Q>|Q>?O1S@IQ>|Q6qO1S@JO3S@KO1S@LQ1DQ@KQ!sb%MO2S@NQ87Q>AQ@HQ@LQ@Mg033TQ>@Q@K!#Z7B>?Q@I!#Ww%@IO2Q6qQ@J!s7'JO2O<S@OO3g034=!sy$G!tK%Q@Og034fS@PQ@GO1O6O6f0O4Q@N!#Za23!#Za$@Q!s902O3S@RO!#Za33O!#Za%@S!s>45dO3S@TO2S@UQ87Q@QQ@RQ@SQ@T!#YkE3!sp-!#Za-!xk&V!#ZaP!st/@V!#Za3XO4Q@U!#4}%4!#4}14!#Z9&?O!#Z%/O!s>+U!s>0U!#ZA&6xQ2Qfv!#Z-=!vu$!%jI%@XO2S@Y!#MY&!%reB!,|o+!#ZC,H!#ZC&>q!~S/!#Z%/aO3S@ZQ2QfM!th0t!#Yy-!-@u&!#Vi+z!#Vb0!#QV&Q2!%rs2!->_%!#RO9f!y'$!$Ji$S@\!#Ng%!#f$$!#RL-!sI&!#RL234!s`&]!up%@]!#R<3!sI&!#Z+0!-<2,!sP'`!s<+!#Z++>Q!&%s$1!#Q|+!-:H&@^eQ@^!#Z++PO!#Z+8Q!#Z+7!#^d'@_O2Q?q!#Yx6Q!#Yx?R!sh+`!vS&`!vS4!sP1!#Yx8S!sn+a!va&a!#Yx9S!#Yx<T!#Yx>T!#Yx<U!#Yx0U!#Yx9!sM'S@beQ@b!$@Q2D!$@Q37!z\17!z\,V!s3,!w8/7!zd08BQ1WQ8A!vo4!+#f%!#Yj>GO3S@!-S?%@!$HS%@!$HS4@!$HS5<B!vc7!s<'!v\/;!%l,%;e!vN2!s?&S@eeQ@e!%L$>J!vS&S@f!yV&!'wi'!&<J7!'}v&S@g!sV&g!sV'!#Yz:v!t1+!'ws%@!'ws&!#Yw$@4Q8{Q@5Q8Of6!#Z0%N!#Z0-Q90fO!$9q&!'raR!$7},!#Y-&!'rF'!'r;'!'r0'!+Aq+eQ!'qo:!'qT'!'q>'!'q0'!sn+!'rm+!'qB'=O3S@i!s=&@>Q!'pa:@j!u/&@j!%Np/@k!$9S7!%yO,!'p%$!s1%B!%yt-!%yJ/!%y',!'oS$!s1%E!sW3!$9V~!$4v$!%x{@!-gl$3Q!'nI~!'nIN2!ta-!'n=MQ!'luD!'kFD!'izD!'i7D!'hbD!'h5D!'nB,!'d63@lO!%{f~!%{f5!&';NaQ9bQ!'b7'3!#]J$;a!x=$1Df@Q1Tf=!'b&09f;!/-$&!s[$!-QJ&W!/-i&9dQ!'`z~!'`zS@m!%~m-L!%~m'!+-^'!#=>&!&54'!%~]+;}Q8j!$q]+fO1O1!s_$!sW+<z!s|$!#F|%ZO!#O0&!&rs&f?fEfVp+01Bp!->s&Ep+01Fp+01Jp!'`I/!&g}%!%~=,!%|$%!%~C$!#`D$!#`VB!#NM$;:!%~$2d!s+$!#_t~!#_tJ;i3i!'_6$!sf%i!s+$!#`25i3j3PG!tK%j!uO&?G!%~u4?HO2S@n!%~u+!$7|$@o!%~u:!#S0%fWO2S@!$^&$Q@C!#?v%DQ@p!#?v$!'^>02NfNO1Q@EO2S@!%Fa,!'+6$!si/1[Q@!-/[$f0!sp+!-/U-!$:?'1lO2S@rQ!$-y1!#;:%sO2!t5/!tS&OO1Q>!tS$!$[j%@u!',b-!#OZ%v!tY,v!vP%@t!tZ8Nf}O1Q@FO2S@w!t=,!s{$Q!-0x2p+01e!tk%x!#Va2!'>|+@y!t@6!#Vd$@H!t-2!tR&~O1!%0m$!s~5z!s~,z!s~/f0Q>Dg035DS@{p+028!#cL%@B!#QC-S@|!$y_5!'d#%O1S@}Q>GfPp+01UfZfLf0O:!w9,@|Q@}O2Q3qfPO1!tX%3hQ@|!#5i$!w`/!xC$9!yo$!u9+!+,%$@~!tP64!${1'!t+$Q!t+'!v-%QO1Q6vO2Q@~!t63!-Ce$>mO2SA!z7&!vh-p!-J|$!$8^%!x$1hO!#hn$!tj%6!tj$A!tE,A1!v}%A0!v}&!uR2!#eb&!sf1!$}]65!uR1!&$D$!&vs$!sq%;p!+yg%A3!z1$!t7&!{'+!-eh$A4!t&67!x$+A5!t,%TO!#G;&P!zl%!t2-1O2Q>PO2SA6f^O6!uI,A!-=$%!sv$2SA7!t966!u=1S!u=4<!v5$!}\%!%%F$=!$3Z/3O3SA8!uO/!$\U$!t9+6p!u@%9!&xv'^!u7,!t+$2!x55j!x5%SA:f_O6SA!'b`&<Q?!uQ%:!vd/QA5O4SA<!u/0=!tl%2SA=!wF/!tx%>V!xR+:!v;%>!v;69!wN,?!v>%V!wN-!%,e,EO1Q?\O2SA@f|!wI/1[QA@!uS3k!zb0!-i8$AAQA9!t2%U!wJ4>p!$I^$!wJ,?Q?^!uC+?a!ss+;!wB1>:!%,?$!u$5FO1Q@:O2SABf}O6SAC!t$&>Q?]!u0'B!vF4QA?O4SAD!tm0?p!#ee%1!&`B%Q6~!#6U7n!xB%E!$g&'Pfb!ta,GO1Q?`O2SAFf~O6SA!-Ki$@Q>9!t\$F!u_$O3SAHQ81!w&01!%4C6p!$MP$SAIO2QAEO2SAJ!uB&!$=N$AK!~k$SALQ!->[$!#3,+K!#?A$!s='SAMQ88Q!#E+%TQ1@!$~#$2R!s4%Q1@Q@PQ1T!$iX%!%GS$!$iX&ANQAL!vr'J!sc/!t\,!t3$O!sB/5HO1SAPO2g037ASAQQ1!#F_4[!tY0!s19[!sS&3xQ1@g037g!s7%g038JQ1[!u&&4!{?%3B!s^$KSARQAKQA!',A&AOO!#~?&!s=$O3eQ48QAPg038n!#eF&!s%$2!-Ic$!t\9?!#f<'!#kr$!s>'vQ5H!sA&5HO2O<SASOB!wH&!s,+!sF$!w\'!$De%AM!$Ab,?m!#J8;!$132fQ?;O3SAT!#sQ1SAU!#Sw1!+nh$!$fW3<\!+EU/!&NH,!%|5-!#SUE!$`4E!s+451Q5=O3SAV!s7'!'cd-9!#VY%7lO3SAWQ5IO3SAXQ4}Q9J!$bjgJQ4}Q!+jO'!#P++!$1b8!'e#99O6SA!&aBA!u+%!+ka+7!#P|mn!#PU<!#3d/f2f3O2SAZQ7w!$a0$SA[!zf$!$aM%f7Q5PO2Q1qf9!sb,5Xf7O2SA\!#3T$AZO!#a:'!#OtWn!#@?/Nf[O1!/&m$!#AX6K!#5a19O3SA]!#<Y321!#:+/!+zf$2Q3q!t+%!s;'!sP$QA]!t'/z!tR&f2fAO!#L~$^!#LJ+2~!#CZ2!-N,-f`O!vp$!,XU%AK!#6z$ALQA^!#8t$_e!sl$SpB213@p!#N8+!s2+!%{G+!#E%&RO1Q6oO2QA2!#<1'!#B]'49QA4!#A|,!#Ae/!,Gy&SQ2TfSO1O1SA`O2QA7O2QA;Q!#?C'!#?4-2NfV!s[+V!%:`%A>!#>`,!#>N+42QAAO2QACQADQAGQAH!#4e%<!#sf1<O!$%e;1@Q!#4K?p!&Zu+!$=8%7Q<\!#`cI!$mBG!#`5%kO2SAaO3SAbQ4}QAW!#3Zf!$m^$Aa!#3ZI!u#F7s!$n`$Ac!tt1AY!#3M~!#3M2f0f6O2QA!%Lf'f!}h%!+wW$!|2'A!,dL%A\O2f9!#3-l!~r/J!~r28O3SAdO2Q>S!~`+!,2x$!%m[%Q!-SR&r!~t$4Q!sK,p+020QAd!t%/r!sV&f4fJ!~p1Q!~-N!%fN8!sL$!%=B$!$b/$>FQ!%\;$>L!#3p2QO1Q>lO2SAe!#5r7AO1!$bW$?Q!#Q~1Af!#D3+f!#P:%e!#P:%!$br'2RQ6x!sN+6!%2?%2PO!#3|&HQ2b!w+$!%H2:f0!%G~%!%Uc$4!+qH$12KfPQ?[f1!,SZ'!%Hn6?[!%\8/3{!'H}%!sT9A8!t90!sL+!t,+f0!%IN%VO2SAg!tX&Q!s='!#LN$2SAh!vX%!th0Ah!u2$!t{0!s['FO2SAi!t7/!-n#&XO2SAjO3!w}3YO1Q@ZO2SAk!w}8I!z}27!-DR6o!#:n/!$^n$Al!xD,l!xD&k!#<{+f!,tD/AiQAg!uJ1>X!u0&WO2SAmO3Q!,UN$!sC$2G!ur,;!w>$G!,UN%1I!,UN1N0!#G-$k!vD,HO2QAj!,UI&!s:&f!%Z&%!s5%IfY!$iA&!s7%JfZ!&7M$2Gf[!tN$!vf1\O1Q@[O2SAn!vf4!|I$?p!#>F42!vV0@!vV%o!vV,o!vV&nO!#^/&NQ6y!t`&KQ!-sW5p!-p|&MO!%P=0E!/A%,1O1Q!/@t&TQ!/@K'2!#<q$pO!$pc&!/,/$3O!//5'A!uj$3q!02l$!sr$4O1Q?!#4X$!v025O1Q3CO2SAr!v055O1Q>t!v05!$Av$As!v3+E!v3%t!v3,t!v3&r!yc&12ci3k3NK!'mP$k!s9$!%To$!%Ti%i3l3r!,d&$3l!vQ8KO2SAuQAu!vT2Dfd!vT'!vx%!xS%O!/%{&!$-g&!#l:'!/'g'!v_,p!%CS&!/4@%!%^[&OO!#Ur,OO1Q3<!ve+!$7]&D!-mM02D!-mM%!w00p!$-7%!w3%v!}}8Q!w6'!vy5!$r@+Aw!vy&!&/<'i!tI,E!&fO4!#Y\228!x+%xO2SA!+Eg3!$x{$1[Q7!+>}39!s^%!/K|$!#Xb$LQ!,C}/!&fy,!$5w$27Q7[O1!&f~9Kp!$_1$f!&bB+Nf!&f~B!,J-&f!&az+Of!&f~GMp!%+l$!${U$!sW'M!wn6!#H^/p!#H^${!wx8XO1Q8@O2Q9{!uq+L!wx%!&^n+A!&^n%A!&^n+!&3=BA}!w\0JQA!+Dk&EQA!+Dk$A~!wK&!$zO0AO!%dh,K!xr&AQ!w}$!tp'GO!#^K/!#`e'F!#cz'4SB0!&gI8CQ9p!&eJ$!,PX&!x,-M!wP/SB1!&gI8DQ9t!si%!xp0!+Q=%!si12!&g779yp!xy3!&aR$!xy/MSB3!&6l/!&fs9!-nx$B4!&fsIRf!&fs1!#3T$!&b|&R!tU'1!tW,!wo&RQ<!,Z7,R!';A$!&fG'!wU5M!wU,!zc6[!zc/s!zc$B5!zc8[O1Q;eO2Q:!/<1%!#pk$B!%6w'QB6!z`%B!%6y&!&9V8B7!vb5;2!&fPDB4!&fP/!+'\$B8!vR+Q!xg'!te$9!vU2QQ!+R2/!y[&GQ!#4M1!'<\%O2SB:!&f@$!vp+;5O2O1SB;O4!%Nx5rO3SB<Q<FO!$}h,B<O1SB=Q>|Q<FO1SB>O3SB?!$JWBB<QB!-Sc&B=O2Q<FQB!,=m&B>O2O<fGO4SB@QB?!$zI/sO3SBAO1SBB!w[$U!tT$!/Ie$BC!$zO2JO3SBDO1SBE!sT-!/Gb$BFQ8>!$pX$!#9K$3SBG!':P2;yQ;z!$F,/yO3Q2QfeO3SBH!$Go/?!$y00SBIQ8U!s<'SBJ!$>]+!$`}$!$>]'@9!s_&Q2V!s3,!$<H&SBKQ8Y!s>'SBL!$FI;|O3SBM!sM&!+B9$QBN!tc2OQ8\Q!sL+P!$?1/!$ng$TQ@3!$>n/SBQQ8_Q!$o5&BR!$q`7f~O3SBS!|i&!&dJ+BTQ8`Q!s?&SBU!%Wo:1@O3SB!-;E%BV!sf,W!$?B%!sB&SBXeSBYQBX!$F{+!&mZ'BZ!$F~2!%qo%!$F~1!&mO&O!$z+,!s:,!tJ,[!$G5+!&n&'B\Q8ZQ8y!sJ']!$Fi+!&mQ'B^!vw0!&m?$TQ=:!vw2_!$F]+!&m?'B`!$F`5!&lg&!vx0a!$Fc+!&m/'Bb!$Ff5!&m/'!s5+!sk,c!$Fi/!&m9'BdeSBeQBdQ8U!';E'Bf!'>J,Y!vv0!&l{%O2Q<Z!v`/gQ8Y!&m@'Bh!z{0=G!zc%=G!sb&!s['iQ8\!&lr'Bj!vj1!#`y%=K!vj2kQ8_!&lW'Bl!u},9h!vT0mQ8`!&lJ'Bn!vM0!&lJ&<A!sV,o!'>B&!&lM%BpeSBqQBp!$F]/=S!uB&!{O%O2SBr!&kG8!/gc&SBs!}Z&!%cK&SBt!$FK:p!-b,$!s_&!%c8%B!%c8&SBv!$FQ'90Q!$y27!s%+!$Et26!$D`37!$x8'!,6N/b!$Ei><!$E`;!%W|'@>!$yD,]!$E[7!tk3!tb,6O3SBw!$Fd3!$f/'e!%ZH7!tn,!$H@&!sj5!$GB'7b!tn-e!tn:!$G?,Bx!%Yl=4p!,7W/2!#e-18Q7h!'Ah6!#rw&!,8G-8!#rw0!sO/^!sO;O4O4SBy!%ZH~!#sK$!%Xj+a!%Z50SBz!$G[~1!%[n0!,8\'5cO2SB{!tW0|!$E5CQ!#h<Z!$~`O!'VO-B}!#ib_B{!%Z&0B~!su`!%#Z$!+$R+C0!suC!%[C,!sH:!%$#-!v~V!#k:$!#z]5|!+Ac$5EO3SC1!&w#$C2!wMH!sh%C2!&RC'!#xe1O8!$p8k!$Jm%Q!#7+:!%[j'3!#<5'f8O2SC3!%[t-SC4!sP2C3!0H5$!sF'5!#Lb%5R!0H;$T!$q5$2!%&=%O2SC!+B[%f8Q1UO3SC7Q!'i-&f9!s9&8!#9k'!-[1$Wf9!/+|&C9!#Ml-f7!tt%!'-p$SC;!#M\'f7!-[l&!%$V'!/wV&C<!&vu$C=!#Ma'C=!#m9$C:O!#zr4!$L-mf0!%8\2iO3SC!,0S$!sA21TO3SC?!sA%2VQ!s1/!sW%p+02aQC>!sA$Np!$5G$f<fHfg!$sK$_p!-P;%2YO?SC@!#o%,!$JsC!#Qq22!-\B-p+01MO3SCAO2SC!%:$%CCQ!#Qz0!sY$=RO!#bi3!0@&%SC!+HE$SC!%[P+CE!wP&BO2!$L7~!$L7X!$Ks-[!#U55!/I4-frO3O2SC!#Df%CG!v<2!sS$<BO2!'m'$CH!&|,$CI!v&,I!#U7$CFO!&\+<K!#^f$!x{$1!&\+HHp+01ofmflfkfgff!&|,8E!&|,-AyQA}QA~QB0QB1QB2Q!#ZE+2Q!#Va:2!&|,AB4!sd$8O3Q!#V?;B:!&|,$B;O4Q!#T0$BBQBCQBEQBFQ!#S':BHQBIQBJQBKQBLQBOQBPQBQQBRQBTQBUQBWQ!#Nu$BZQB[QB\QB]QB^QB_QB`QBaQBbQBcQ!#K;$BfQBgQBhQBiQBjQBkQBlQBmQBnQBoQ!#HM'!#H2$!#G]$!#G&N!#CA,!#A[D!#@WD!#?HD!#>,D!#=XD!#='~!#='UC1!&~u$CJ!#<jNJ!#<j~!#<jIC4QC5QC6Q!#;Q$C8Q!#;''!#:o$C<!&~9$CK!~y,K!#:O~!#:O+Q!#9'U!#8V$CD!u'&L!u',L!#8&~!#8&v!#7[$CH!'$z$CM!uA,M!#7A~!#7A8!$+w:!&E2&3!1/g$!&E2$!&E+%f[f1f5fSfKfCfAO;p+01K!&iVX1!&iV&!$&O4AmO3QA_!yy'012QQAg!&hO,!$#p$mO!&hO0h!s+'!%@dh!#<|&@q!#A_$!#<Z$@wQ@!#w?+!%rp$CN!x7,N!$\P%q!x7$Q@rfuO6Q?FfYO6!#i4%6fVO2fFO6Q@nQ@o!%/;$GfVfUfTO3O<O!z/%!u9%L!%v0/0!%v04!uk$ci3m2_H!sX$!+q2$k!&H$,!uh%!uq2!s+$d!&oaB!xq%!sLHf!sLHg!sLHh!sLG3l!sL712R!sL$212k!v@$=!s+$!|/$!&nb%l!s+$jQ5ueQ43Q5vQ5wQ1=g039SSCO!zK&COO!&UH&COQ1GQ1!1:c&COO4Q!1:t-COO4f1g03;8Q!/<8+C!#t7%g03<_p+01R!-oT%Pp!/<n&R!%yr&1Q!%yr-!$lA$P!y}'1N!#ra$!#rt'!$$K%3f2f1f3g03>^!s\$!s6$nf0!/1eT3!&W2&1S!%JE$!/'m5S!&jX+f0!&jU,DQ2\Q1DQ6l!#M~&[Q6kQ1cQ16O1SC!u>$!/'f3kQ!s?$!$r[$DQ2]Q2`O2SC!#hr$!s$&!wo$!/1eU4!uE+T!uE<T!#Pa$!uE,m!uE1>Q!uE-mQ!u=:m!u=-!u27g03@ZSC!x?$T!xZ&!+wk/!'qH$!+wk'1!'kC$CS!x]/!+k7$CTO3!&gS$!/1:'!/40$!/3X$!wK&!/3S0!u+:F!u+<!w#J7!w#+W!w#%!/0#5W!$Ba$[!$47&>!//r'2m!ts'U!s<$!u%,>R!u%&!//x2!s?'!yF+nQ!0W]&!u/&!w&%X!w&&W!w&0Xp+01VO2SC!$I~%!y-$2SCV!w,/S!|d&8f7!//s26Q!//K7Z!1/B$[Q!//K2:O3SC!,^R&Q2u!uf,CW!uf/CW!uf&!//Q2!s?'!uf+vQ!0V#&!wo1!tY'[!-?'$[Q!//X2;O3SC!//X'2}!tY-!//^/CX!tY&!//^2!s?'!tY+~Q3!w?5\!w?&[!w?0\!vD$!{C+X!#4w2W!w9&<f;!-~|,!/1q'7O1Q!/1d+3!#Zg+!uU,>O3SC!/_{/CY!t~%!//I3!s?'!u?'39Q!0S<&!vp'3?!t1,6!s|06!s|'!//L3!s|3@Q!0Qj&!v;+`!v;&_!v;0`p+01^!v;+\!v;3[!v;&@f?!v;'!$=?$;O!$9[$!v,6BO3SC!/2P/CZ!u/&!//L2!s?'!u/+GQ!0P_&!sP%!/0G-6\!sl&!//O3\!sl2MQ!0O8&!us&d!us&c!us0dp+01b!us+`!us3_!us&DfC!/2<,6!/bj/!ul+FO3SC[!tp&!#5D2!s?'!tp+TQ!0Mr&!uV-`!sd&Z!uV3`!sd2YQ!0L^$!uT&h!uT&g!uT0hp!&5f$!uT&d!#3t$\!uW/!-o:$3!&o0$!$Pb'6a!}<&SQ2T!1-A%!t_1!uk+JO3!ti2]Q!0Ks$g03BUSC]fE!#c<$!sa$3q!0K0$!0Kc$3g03DDp!/0J'!u1,!s6$j!u1+h!u1%^!u/,g!#:+$_fLfK!$Y\$1hO!$Y\/!'n]%@?Q!%W=,\!-K931dO3SC`Q2NfuO!%-w%!/1_$d!$?{$\!su&jO1Q6bf1fQfYfifmp+01T!%W8K1!sV$k!uH+i!uH%a!%W8+Cb!%W841!#]O%1h!%Sj$Cc!s902O3SCdO!%Sj2!v$$4>O3SCe!s>45!uf$fO2SCgQ87QCcQCdQCeQCf!%RtD1h!sp-!%Sj,!wg'h!%SjO!st0Ch!%Sj3MO4QCg!xL&i!xL2!v_$Q8>QC`Q2Qfi!%S:<1e!&-B?!%S12fzO!$+7&!ss%!s8$O!&-H2f|!sM&SCi!#WT0!$/[$f{!sm'!$/U,!s[$!$/R0!sn+O2QCiO!%OL1!sD+!%OI4f}!tO+jO2Q1WQCj!u]2\!sM/!%OC4f~!sh+!'I@%CkQ!%O@4!sM+!$/[5@O!$/[3!$/X+@!s^4!$/U'!0[+'!s5+!se,!$/R,!sM'SCleQClQ8U!&=n&!vt,6x!vp0!$ZJ%O2Q2V!s3,!vt/!$Zl&!vp%@YQ1WQ@X!vY4!%Y\%!vU3!&=z%SCm!vQ&m!vQ4!&>E&!vM/@:!vF7!s<'!&%T/!/Ak%?`!v12!s?&SCneQCn!%Nx2AI!sD&o!x{&o!u~'!$/I->!sD&>!sD'!+F>o!%KN,!+D>D!+BwD!+AX,!%Dp~!%Dp8Q!%Ai07!%Ai'!&n0&@_!%AZ,?qQ>u!$TF+QO1O1!sP$N!s5&Q7D!sm$!#4l$2EO1Q7F!+@b%lfnfofpftf|p!+UE&Ip+01o!+@Sa70!%A62!+@8~!+@8@C^!%&i$Cp!%@D/C_O2SCq!%@D'!#=o&r!%@D%!%=5&FO!#Jl,L!#t4$!#hM$!#^a%f0Q1cQ9LO1SCtO2QC!%]C%1[QCa!$KZ41h!$KZ&SCuO2SCvf!%@42!'aJ62N!0c@$!tX'M!tX%wQ!tB0CbQCw!st+!0CJ$!$Hv,LO!'HU0!+mF$Cx!$h#&J!t',SC!s9$1!#Rk:!$h4&1n!'14,HO2SC!/=&&KfC!t;0cO3SC{!/97'!#Si8C{!s}&m!s}-GO2SC|!$hX?!t7/d!#TL'n!$heBIO2SC}O!$he1f!w^$~fq!ty1C~QC!/<r+!$_?+fvO2SD!#S7-!$h\'KO2SD1!&,G,!#S^0D0QC}!sx7wO2!s0&JO2SD2!$g<Gfy!$g9@fxO2QD1!$g6+fxfK!tL%2GfyfL!$g0+fzfM!$g,'NQ2G!u7$012N!$^W-1!&P0/!yg%2O2SD3O2SD4!$^W25!$Vd$!$Q=&5p!#En%!sj2c!sj%!1U'$!#z]$6Q6q!s_,6!$^c,!$UO'@n!$^c;!&#@&f!$Y\+8!$X3,`!wc%!$\47!u604QD4!u7/4p!#JI%D3!tz-5Q><!u[-!vH&kQ!uG$!u,'!$dk%!$WV30!$WV-!$\&51mQ@x!+Jb%p!$nd$!uL-7!uL0!x'%Q!$j\2!|F1>H!$qx%8!#a`,!uj-9!#8\$!#]_-6t!#W8$TQ?ZQApO2QAqQ2vQ!1-i-6O!%$I&!%CK%SD6!0g;/D!/V:&7O!$k$&7!%<R%O2!{v58O2SD8!s3&!'IA$9^i3n3Hrb!w|$n!s+$Mi3o3RBC!s3$oi3p4RBA!'Mt$pi3q3RB0!s3$qi3r2N!'@c$r!s+$O!s+$Q!s+$Ri3s2rapB013s!vZ?B!/TF5Q!v;%!va$@A!uQ&RO1Q6s!vU'6uQA`O!$n;0TO!$jW+!0q:&!%BK$1!#F>+!%+@$!#CS&!w4,W!w4+!#\?$!0pF1!0V^-!%/Q%@:!w-9YO2SD9QD9O3fN!tl,Z!tl&g03FEQ9^f6!#PI%D:i3t3HeqpB213t!vQ$n!s+$!':p$o!s+$p!s+$q!s+$r!s+$!';&$!':|%f~f4fzfvfnfffbf^f]f[f8O!#wu$!#w{32p+01YfWfVfUO9f{!'aVa!#8h4D2!&=w/012QQC}!#v~2D2!#v~03n!s+'013KQ2XQCxO1SD;eQD;Q@{!}s%C{QCaQCuQCyf!$vm%OfC!%RR,CvQ3qfG!x#'!#>7,!xN$!'Y>&Ca!x-%!#>_&6c!%LC,d!%MJ+H!xp+dQ6cO!$tj3!'Ym/OO3O2SD<!#?9$!#V>'o!#<}$!#V>&k!xg%!$=E+D=!#xC$D<O!%Qn-D=!#A25j!#56'!tm$!0{U$!%GW-!#3|$0!#=S$2SD>!tD&l!tD%?!#CQ$D@Q3qfJ!vD-D?!%G<'!-9<$DA!%G<=ANQD!,\_&D>Q!%Ft2!t<$!sk$BQAPO2Q!%F_^ARQD?QDB!#W\%DB!~2+!s=$!%F&'Q!%E&&J!%E&$J!%E&-!uJ$O<f0O4QDA!#W?%mO!#W?0mO!%7C8!%E32]QATO!/51H!$Qk0!%Dt-!$Qw1!s2+!,2dH!$2lEAV!%DH$DCQ4}Q9N!%DHgNQ7n!$L9+!srC!&<<,!%DjP7O6SDD!tZA!uN%!$5?3!#Px]!%897!|+$AZ!%D?$4!z:'f5f!xb$aQ1qf8!}5+f5f6!%6_+f3f4O2SDEO!$5+:!$4lB!%DC2M!#3u-SO3SDFO2!#3u0!&CX$!}3$G!{>&oO!%C~'!sg$!s;'QDGQDF!s~&f2f7f=!&MI/!%Cq9!%9_-fP!#5J$H!tS%D?!#3W$D@QDH!#E]$Ie!#9=+Q1TQ3fQD=!,&R&1l!}92l!}9:!%AP3!&WW8!s605!&Wg%!|\b!%A<%V!|Ng!%O4%0!++h%C!'mx$!%AOu!t,%t!t,+!u4+DD!%ATc!|5<f0!|/$A!'[N'f2!uY$!06f$q!|Z,!yB$5U!%A\$!{y`6!#@`&20O2SD!%[J%1!&p0$!%@v,!'g:-fRO3SDK!{y%g!sX,QDJQDK!sT&f2f8!$5`$!#m9'!{10!%@V@213c!uh,Cs!#Vc%!/+<%CpQCsO2O2eQCqQCr!$7A&1lfLO2f>O6fxfLfKfJO3O:i3u3LRb!s{$upB013mi3v3Sb!'V~$v!$6hBi3w3Sb!s3$3w!$5/Bi3x2Kb!sR$x!sREy2C!sR%y!$6/Gn!sxEz2r!sx%z!$6[BO7i3{2H!sT%{i3|2g!$<j$|!sr$bQ5ve!#K4%!#KH;f1Q2L!$61&2MO3Q2mg03FdQ62Q62!#wA%R!#wA/Sp+01Q!#CT'OO!#yo1!0v,%f3!0cv%3Hdg03JKQ6!$[z%QC]f!0J/$!#@T$3qf!sg$Nf2!#vW%L4Q61!t:$QCSQCTf4f3!#6-%!,Vi1!$1e$!#v$1D!#v$4LO3SDLQ2Nf]O!#v$&V!s?%2SDM!s\%!sx%RO1Q6Kf1f9fAfQfUf{!#v$L!&UB$!v:+!-QY$DN!#v$+DO!#v$=!+wp$SDP!s902O3SDQO!#v$3PO!#v$%DR!s>45dO3SDSO2SDTQ87QDPQDQQDRQDS!#u2EP!sp-!#v$-!$5q$DU!#v$P!st/DU!#v$/ftO4QD!&Xh%!&D;$!xI-!%vP$8>QDLQ2QfQ!#u}1C!&?h2!#up?!,=_3f!,=\1!#R~$!,YG'DV!#up7!,=e6f!,=b4f!,=_,DV!#up3!,=\<f!,=Y'D!'cY%DW!u]2\!sM/!#up5!,Yc'DX!#?r%X!#up6!,=b9fgO!#um9!s@,!#uj0f!,=Y,f!,=V6!sG+SDYeQDY!&Ex11XO3SDZ!vu3!sG-YO3SD[!w%0D!,9{&Q2V!s3,!w,/!s;&!&yB=1ZO3SD!#uj%D]!w5&]!w54!sI&!&FV=1[O3SD!%`|$SD_!w=&_!w=4!sI&!%-`7p+01\O3SD`!wE7!s<'!%-]:]O3SD!08s%Da!wI2!s?&SDbeQDb!&Fv=!0Ap$!sQ$c!v,&c!w-'!%#T3fp!xE+d!sS&d!sS&!#w@z!#Ph:9E!/5A=!/4z/!&Cm29B!&C[~!&C[79O!&CC~!&CCHAa!&C6;!#zM~!#zMF1_O!,=#51gO3SD!,=#-fx!#3}'!,<|0!s?-VQD!,<y-fxO1O1!s:$!sL&6p!0=<%1g!$5H$_!#XX+!sD/o!,<s'TfVfWfXf\fdfhfpp+01W!#{1aC\!#{1~!#{1QS!#^^%f!#{10TO2SDg!#{1+!$M$$Dh!&<O72wQDNO2SDiQ1TQDOQ!1wS&!#yL0f4!#vs/JO3O3SDj!#r~/KQ!#r:1C!#S[$kO2SD!,:=21!,:='D!-eO21!-aZ$Dm!#pv+1!-fA/1MO!%N2+1!,:_,1!&2T$!#bh4R!#|t'Dn!#s>8!#E8$!,:{/1Y!#s>U1UQDlO2!#E=1KO2QDk!uF-!-dl/1L!uF/!-,m%1LQ!ux$2!#Fi+!uQ/6M!uE%o!#sB:!-hG21FO2!xD$!tb'!,8{/1X!#sT21!'J1/1NO3SDp!s6$!#~cCYO1O6QD8!#qn%}3Hr!%\t$}i3~3ridpB013~!sp=QDp!sq&X!#p{,!2J3$!#~THO!#~T'Y!#~TB9O2SDq!#~T3`O2SDrf\!#~T0Dr!uN%1!#pZ2aO2SD!#sF-!#~T';O2SDt!#~T<sQDq!sx7bO!#~T&:O2SDu!#~THd!#~TAcO2QDt!#~T,cf;!#~T'df<!#~T,ef=!#~T'>!#~T2!s:'!x2=!wU/V!wU+`!#yp71ap+01!+6x+1O!%%#0WO3SDv!#vQ&1[Q!#EZ&!#z00!#y^9D!#pN%!w;-8QC|!wY'13}!s+$M!s+$o!s+$p!s+$qp!#y&9!{#$s!usJU!us+_!{4->!#y1,!uz%`!vH%!uz'?!uz2V!+9v,[QD!%cX%3UO2Q3X!#y>+!+BL$1!#Ij,C!#JD-Q3^!vB&E!vB+EO1QD!#|z9FO2SDwQDwO3fEQ3bQD:pB!#xL'}!s+$!#xLNff1fbf^fVfNfJfFfEfCf5O?ff!#x$tu!#x$4Dq!#x$3u!#x$1!uI%}f8f3f6!-7c$!#z531Sfyf8f7f6!$s_%KQ2XQDjO1SDxeQDx!#xQ%U!xv0KO3QDN!#:<5P!#:<+yf5f4fqf7f3!&LJ0DNQDy!#j5$!&w]$DiO!#xa-LQDo!sE%!/Y<$1TQ31Q6L!sK+D6!#;y,!zU%!#;|/SDzO2SD{!t>'!&N}%!$'e$O!#x:/zQDn!t:%!sA$!#wy+CV!#?x%|!};&O!$:z'V!#wX'!&I:$D}!#wXA|Q!#ZK$CU!#wX4!1_K&D~!#wXgCVQD!+''&D~!|L+!s=$!#wX47!#wX$7!#wX-!uJ$!#wX&}!#Xr%U!#Xr1UO!#mE5!#mB4!s+$;Jf4!#m814Q4m!%I_%:]!#m=a!#t=$B{!#m=f!%Do$!#ve4!#vCP6O6SE0!u+G!'wE1!#LlW!#m+4!zd$5P!#v8$3!xr'f4!#v8$qf!&6]&D!%;'$!,vo1!#l|B!#lv+2Nf:O!$'g&!2q@$!#D[,[p+01YO2SE!#uP&WO!#ue'!s^$!s;'QE1!sr&f2f7O7!uk$!#u`9!0om&!tB$!&TA%QCV!}S%D|!sF&O2O2SE2!#uX-D{!{1&T!{12T!{17!-cf84o!#~df7s!#rx/SE3!y~CE3QE0O7!y7p!&wy$!#s:%!v|$5PQDE!#s;$!xuP6T!#5f$!2=O&!vv&VO1Q6SQ3=!s?&f2!-0W/oQ!wf0!#pU,!#r5C2N!&$A$!xr$!&_7%QCS!xr&f!sF&O2O2eQDgQDhO6f_f4f3!+`R$O:i403LR'pB2140!#;^%!,-8$}i412!0WY$4!#rE$~Q5we!&w&&!+t6%?!s+$@!2&w+Kp!&js&M!$}p'LQ25Q47O1Q5jO3!#Si%!&6h%Mi425ATOPR!tR$!&OJ$!#?[%!%'GF3q!sLHr!sLHN!#sJGO!sLHP!sLHQ!sLHR!sLHs!#t^Bi432SHpB0143i442GR!s2$4!#weC452A!sR%5!sRE62GL!sR$6!sRE72C!}h$47!sRE82WF!sR$8!sR?2!sR$94Hoff!sT$!#EO$!%8S%i4:2Hv!s>$!+TA$Si4;2Hk!s8$;!s~21!w+72q!sLH0!wR21!wR/!sL+1!sLH2!sLCi4<2M!wf%<i4=1!uW%!+x^$Li4>1!v$%!%1w$!#I/$Bi4?2st!s>$?o").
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
    + replace (602928 + 80 + 8 * sc) with ((602928 + 80) + 8 * sc) by lia. apply u64arr_write; [exact C2| rewrite L1; lia].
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
  intros st m m' W (WF & CX & GL & AR & GR & SH) MU WM HW.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  assert (D : forall a n, a + n <= ATOP -> disjoint_from W a n) by (intros; apply W_high_disjoint; assumption).
  atop_facts.
  assert (TC : forall A cs, rw_cells psegs m A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegs m' A cs).
  { intros A cs RC HB. eapply rw_cells_transport; eauto. }
  split; [exact WF|]. split; [|split; [|split; [|split]]].
  - (* [comment removed for export] *) destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    split; [|split; [|split; [|split; [|split]]]].
    + apply TC; [exact C1 | unfold RCTX; cbn; lia].
    + eapply u64arr_transport; eauto. apply D. unfold actives. rewrite map_length, seq_length. unfold RCTX; cbn; lia.
    + eapply u64arr_transport; eauto. apply D. unfold usages. rewrite map_length, seq_length. unfold RCTX; cbn; lia.
    + eapply u8arr_transport; eauto. apply D. unfold unmap_seqs. rewrite map_length, seq_length. unfold RCTX; cbn; lia.
    + eapply u8arr_transport; eauto. apply D. unfold bouncess. rewrite map_length, seq_length. unfold RCTX; cbn; lia.
    + apply TC; [exact C6 | unfold RCTX; cbn; lia].
  - (* [comment removed for export] *) destruct GL as (G1 & G2 & G3 & G4 & G5). split; [|split; [|split; [|split]]].
    + apply TC; [exact G1 | unfold RMLOCK; cbn; lia].
    + apply TC; [exact G2 | unfold RNEED_LOCKS; cbn; lia].
    + apply TC; [exact G3 | unfold RPAGE_SIZE; cbn; lia].
    + apply TC; [exact G4 | unfold RGOT_SSP; cbn; lia].
    + apply TC; [exact G5 | unfold RSSP_GUARD; cbn; lia].
  - (* [comment removed for export] *) intros a ar Ha. destruct (AR a ar Ha) as (A1 & A2 & A3).
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). atop_facts.
    split; [|split].
    + apply TC; [exact A1 | cbn; lia].
    + intros k Hk. apply TC; [apply A2; exact Hk |]. unfold meta_cells; cbn [cells_size csize Nat.add]. unfold AREA_HDR, META_SIZE, NSLOTS in *. lia.
    + apply TC; [exact A3 | cbn; lia].
  - (* [comment removed for export] *) intros b gh Hb. destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Sb0 & Sb1 & SbL & RB0 & RBAL & RBC). atop_facts.
    apply TC; [exact R | cbn; lia].
  - (* [comment removed for export] *) intros rid r Hr Hk. destruct (SH rid r Hr Hk) as [HWr HB].
    destruct (WR rid r Hr) as (B0 & BAL & L0 & BC & _). atop_facts.
    split.
    + eapply wr_at_transport; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      eapply bytes_at_transport; eauto. apply D. cbn. lia.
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
