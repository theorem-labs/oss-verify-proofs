(* reloc-zl14c *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Export MallocRep.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Export PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocRep () := KReplay.lz_vm "#%VqI99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!v7~!v7&4aptr!wG~!wG'4meta00!uj<3nat!sE/!wA4Z00C;!tuyUnpW5Plain:R!t|%Rep7CANSEC15rmrep!wPz!v;&9!tD+9meta_slot!vH25Logic2ex00!wt~!wt+are!wt5!tR%3and!sA:2eq00C3!|p%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!xx>N00C!}|&7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!}w~!}w'7s_areasK!#3TB1C56Stdlib6ZArith6BinInt1Z2le!#5J=Z!s`@t!uY~!uY'6NSLOTS!#5d~!#5d'add!ud<3add!tS~!tS'8AREA_HDR!tW=mul!tW~!tW'9META_SIZE!tX=pow!yR@2!#4\y3Lib5Cells4cell!#;r{!t6,7cell_at!#8Y~!#8Y-:meta_cellsK!vb~!vb-2!uQ~!uQ02wz!#5p~!#5p&m_freed!t9~!t9-avail!#@m;4list!zc~!zc'8!zc$upd!#=68or!#F]-!#Ba62!sEA1!#5V~!#5V&upd_metaC4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_mem!w8~3Mem2wa!#:5~!#:5&conc!#7&;6of_n!#4F{!u`'3le4!#HO~!#HO;;rregions_wf!tO~!tO=9rmrep_ctx!tM~!tM==!tM%globals!wI~!wI?!tQ$area!tO~!tO><!uz&roup!tP~!tPEshadow!tP~!tP=:rarea_conc!#Y#~!#Y#&!}'%00C!#8^;fs!#Is~!#Is&9s_!~^&!#K0~!#K0&r_base!uj=sn!#?5~!#?5&;round_up_pg!t=~!t='5r_len!#9V<moduloC!#Uc7not!zL~!zL'5rkind!#^O~!#^O'6r_kindK!uK~!uK13!#=O}8RunConst4ATOP!#IUzCommon7RunDraw:atop_range!#d5F1!#:p~!#:p=area_lr_lo!#Ld~!#Ld-5!t<%!|U78eq_ind_rK!#_=:1!tt~!tt09conc_aadd!#`W/7is_Some!to:x01!#63;6length!s`83and01K!#MM@2I4!#4I%9micromega:ZM!s1';!#4^$!v2$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL5!sOK7!uFN!vfC1!sr66VarMap1t03!sD@2!sD@1I!sD?!wZ75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#T3<uni!t\?4ki!zL%!t|D4K!t|L!su77EnvRing5PExpr!yLF3Op2!wg8!sp23K!urA1!#gLC2!t3E!v?G5!uII5!t<E5!x\<8B!t<&!sH6!|1-CZ!sT$Checker_sou!y9?bool!#Xr=!sF%1!t@A=!t@0!sR6!|%&4fi!#D}{!#Te&:!#6{$_le4!#;-~!#;-/wr_in!#S2~!#S2Bctx_ex!#Eo~!#Eo&4mctx!#En~!#En'3!#V~~!#V~>?!vr,frame!tS~!tS=C!#XS/!tW&!xM~!xM'optr!|F~!|F02pw!#LN~!#LN&m_prev!#mi~!#mi,1!uH~!uH-nex!#W2~!#W2&5m!#gy}!#HX4meta_word!#c}~!#c}=area_rep!$'X0decide!s:0:!s:%_re!#oh26Specif7sum!#<H$!#Lm76!#Lm$!sB87f_equal!#;n}4Step8rw!#vk$C:!w3~!w3$4PImg5psegs!#UR~!#UR&6SECRET!}@~!}@+a!}@~!}@08a_nslot!#aK~!#aK&<get_!}B$rec!#66~!#66,5!#C3~!#C3/zeros!|k~!|k$>!|k'!#=P%!#bI14Znat5Nat2Z9is_nonneg!#S$J4!#Jb=3Pol!#Lc-!$,w53!#KpH!#LcF3!#Ia5;ZifyClasses7rew_iff!sMB8or_morph!sNB5mkrel!#638iff_sym!w/>7inj!t[:9SatDivModCZ_mod!wW&!s,&!#gN;>pow_po!x-'!$#h74True00!sj<:pow!t6C7div_mo!$6f=div!sC<=mod!tt$bound!sMAneg!sM25!v?$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v6=1!}>~9LiaTuning9zify_done!#Re;:comparison!ws>7!sL%eK!#Rl?!#]9/3!|UF7!sJF6!#V7D7!z?85False!$0X~!$0X%:!#5F$siz!#Ko~!#Ko&8aptr_eqb!#q|<!$FF%!#88~!#88/write!w,~!w,%5c!w$~!#;t3=!w,'_refl!#FJ;sym!#\0A2!#jL;4and!x4=3!xQ?7eqb_neq!sG,N!sG+Nat1N!sd1!sC28!uM'!u1=prod!#nH~!#nH0@!#BV-_upd!u1<!{B&!#nZ8or02I!uIA0!#qK;trans!w7<4of_N!sD34Znat3N!#<P,!sG;!#@z-!u0:!#ut~!#ut<=!#Oa'_ext!v;85proj2!wX<!zI+!#]H~!#]H<!u5+!#EE$!#A~@9not!#BOG9and!sO'!yF7iff!~v%!$3g~!$3g<wr_in_oth!#hB7!u?/6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#E}Dapp!#eb~!#eb&ghdr!#eb~!#eb'8s!$9A~!$9AB>r!tK$!}U+!$%v~!$%v<!tR%conc!$:l~!$:l=!u{+!#:-~!#:--;lr_lo!xh%!uj~!uj=@!xg-!#5/%!#4559False_in!#am~!#am<?r!$@r$!z]'!$?R~!$?R&!t@%!~Y~!~Y,:get!$CL~!$CLBA!v}/!#om~3Lib5Frame3ivl!t3~!t3%5munch!t5~!t5&wmon!$7X~!$7X/6W_high!y?~!y?=8rstatic!#dP~!#dP&;ranges_fre!#xm~!#xm<<ref_reserv!$`>{!xL4?!xL%_disjoint!z{~!z{%=!t8'_from!t=~!t=%B!#Ty'transpor!#?R~!#?R<4RCTX!#:j~!#:j=ctx_head!#ry%!w9}3Arr6u64ar!$#V~!$#V/7actives!#5d~!#5d/usage!vc~!vc$5u8!vb~!vb3:unmap_seq!ve~!ve18bounces!t?~!t?1>ctx_tail!{k~!{k,@!{k%!#3z,!#Fc'5Lists7ListDef3seq!#Q1'!sA%4List!$:P&!sE$!sa:ma!%&9~!%&9&6!|o%!ts?!tW~!tW-5!}0$!x#~3Arr?!}/$!w~-!z]~!z]/2b8!va~!va'9!~G+!t;~!t;'7!~A&!#;;~!#;;;6RMLOCK!#VU~!#VU<RNEED_LOCKS!$&H~!$&H,4!$1f~!$1f,:RPAGE!%/4$!#J-~!#J-;RGOT_SSP!#ZM~!#ZM<RSSP_GUARD!#45}!$4a'3CAN!#8/~!#8/&g!%#N$!#m6;landC!%Ih?;bv_unsign!%,?~!%,?'<g_!#:3$_idx!#8_~Mem5wr_a!#[F~!#[F&7cellval!#[G~!#[G'9cell_rea!$lQ~!$lQ&!uP+1!wr~3Mem8bytes_a!#gt~!#gt>!#]k+!u_~!#R5$?!zU$!#@6~!t?2B!vz'!tB,".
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
  ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#3HCp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g0000g001\S10g002?S11g002]S12Q!s%1g003BS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003gS1;Q10Q11Q15!s\%<O1pB1!tB%4IS1=g0061S1>Q1>!s?+7[S1?g008:S1@g008XS1Af5f4O2g00:Sf6!s1&<ES1BQ1=!s%$Bg00<_S1CQ1CQ1BQ1@Q!sd$>IS1Dg00>dS1EQ1;Q1CO1g00?>S1F!s`$Cg00?RS1GQ!t^$?fg00@DS1Hg00@bS1I!so%A;S1JO4S1Kg00ATQ1HQ1Ig00B5S1L!t=$Jg00BSO6S1MQ1CO4S1Ng00C1S1O!t7$KQ!s?+Pf2g00CJS1Qf:O1O6g00E5S1RQ1Cf1O2S1SO3Q1DQ!u2$EWS1Tg00F3S1Uf0O2S1Vg00FQS1Wf0g00FmS1XO2O2S1YQ1EQ1=f8g00HWS1Z!t8$J?S1[g00J\S1\g00LHS1]g00LeS1^f0!sa%_O2S1`O3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2!tp$TQ1Uf3O2S1aQ1Wf3g00NRS1bg00NoS1c!yU$!yM&dQ1cQ!yD%eO2S1fO2O2Q1>!u'$;g00OMS1g!wg$Q5S1hg00R^S1if:f0O2f6O2Q1RQ1gg00TQS1jg00V9S1kQ1?Q1@f6g00WdS1lf0O1!s:&0Q1lf1!s512!s513!s514!s515!s516!s517!s518!s519!s51:!s51;!s51<!s51=!s51>!s51?!s51@!s51A!s51B!s51C!s51D!s51E!s51F!s51G!s5,g00YOS1mfHO1Q1lfIO1i233n22i243n23n0112300020010124i253n21!s>$5!s>,3i263n20!s>$6!s>,5i273n19!s>$7!s>,6i283n18!s>$8!s>,7i293n17!s>$9!s>,8i2:3n16!s>$:!s>,9i2;3n15!s>$;!s>,:i2<3n14!s>$<!s>,;i2=3n1!uN%=!s>&112<i2>3n12!s>$>!s>,=i2?3n1!uf%?!s>,>i2@3n1!uf%@!s>,?i2A2n!ue%A!s=,@i2B2n!ud%B!s=,Ai2C2n!uc%C!s=,Bi2D2n!ub%D!s=,Ci2E2n!ua%E!s=,Di2F2n!u`%F!s=,Ei2G2n!u_%G!s=,Fi2H2n!u^%H!s=,Gi2I2n!u]%I!s=,Hi2J2n!u\%J!s=,Ii2K1n!s<$K!s<,JS1ni2L3off!sA$L!sA,KO1O1O2O3i2M2mrpB112M!#3;$g00[:S1oQ!#3;%[ZS1pQ1if;f0O2f7Q1jQ1kf6!sh$3!s?%8f0!su%!so%g00]DS1qQ1EQ1?f7g00]^S1rQ!s%gg00^=S1s!#5T$tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20!u4$!s$4S2!uI$!u+%!tF02!sJ-2O3O2Q1Ag00^\S23f:f9f<O3g00`HS24f;g00aLS25Q1[g00bnS26f<f:O2g00dVS27f8!vN$1g00e6S28Q1kf7!vp%O2!#=M$!s+5f0!#=,$Q!#=$0Q1DQ!#<v+Q!#<q&Q1NQ1Pf2Q1Qf<O1O6Q!#;G'!#:o&:Q!#::&!#:5&!#:/&!t4S3Q1Qf=!t49;Q1Zf3Q1_O2!t;7!#;7+7O2S29Q1Wf7Q!#:e1!zK$Q1hQ1if>!zF$:!#:V&!zN%!#6?%:Q!#:G&n!{Y<!{S/Q!{N&Q!{I%?!t%$;!{I&:O!{I+?f<!{I1Q!{D+;Q!yK-;Q!y4+Q23f>f=f@O3Q24f?Q!x}$Q26f@f>O2Q27!w]$2O1Q!xn%;!xnG!wWK5Q1Qf?!wW9=Q1Zf5!wW6!t&J6Q1Qf@!t&%RQ1Cf2O2!t12>Q1Zf6!t14!xZ,;O2Q1Wf;!xW?B!wT$>!xW8>!xWaC!t%$?!xW&>!xW,Cf@!xW;?!xW/?!xW1BfAfD!xW%C!xW,DfB!xW%@!xW0?!xWG!wJB8Q1QfB!wJ-4!wJ4@Q1Zf8!wJ-!sxA9Q1QfC!sx-5!sx+!w{'1O2S2:Q1Wf1Q!#GC$!t9&AQ1Zf9Q1[Q1\Q1]Q1^!sR%;O2S2<!tN%!sm,?!xj%?!xj?F!wg$B!xj8B!xjaG!t%$C!xj&B!xj,GfD!xj;C!xj/C!xj1FfEfH!xj%G!xj,HfF!xj%D!xj0C!xjG!wj<;Q1QfE!wj-7!wj44!v{%4!wg1DQ1Zf<!wg04O2!s$$!wa'!sg'5O2S2=Q1Wf5!sj1EQ1Zf=!sj0!sR$>O2S2?!tW+!sk$C!tT%C!xQ?J!wN$F!xQ8F!xQaK!t%$G!xQ&F!xQ,KfH!xQ;G!xQ/G!xQ1JfIfL!xQ%K!xQ,LfJ!xQ%H!xQ0G!xQGDQ!#;0'!w&/HQ1Zf@!w&08!wn'!v|,!vR$WfF!v|?M!uy$I!v|8I!v|aN!t%$J!v|&I!v|,N!w?$!v|8J!v|/J!v|&fIQ1AfOfN!zA$g00fYS2@fPO1!s5%hZS2AfPfO!sF'jYS2BfO!sF'l\S2C!sF/n]S2D!s7%g010_S2E!s4%!s$'!x>&OfNfQ!x>%P!x>,Q!so$27fM!x>0L!x>'f0Q2@fR!tL$Q2AfSfR!|J%2B!s<+C!s<-D!s2&2E!s/%!tS,!se$TfS!se+S!se+!s<,D!s2&2E!s/%!u80SfRfU!u8%T!u8,U!sW%7fQ!u80P!u8/AfVfU!tG+V!tG+WfV!tG+!s2%2E!s/%!u+-BfW!sW+XfW!sW+!s2%2E!s/%!tv-WfVfY!tv%X!tv,Y!sU%7fU!tv0T!tv/BfY!t9+[fZ!t9+!s2%2E!s/%!th+Cf\f[!sK+!s2%2E!s/%!t\+[fZf]!t\%\!t\,]!sS%7fY!t\0X!t\/Cf^f]!t,+_f^!t,%!s/$!s=+`f_!s=%!s/%!tB%_f^fa!tB%`!tB,a!sQ%7f]!tB0\!tB/Dfbfa!sw%cfb!{9$2aS2FfdfZfVfAfNO5Q1Bg014aS2GQ2GQ!#=x'2G!#94%H!s=$G!#_B$Q1LQ2GO4S2HQ1O!s:3Ig016MS2J!s?$@f[O3S2Kg016jS2Lfe!#9n&2Gf0O2S2M!#4B%EQ1@Q26fe!wG%[g018WS2Nf0O1g01:AS2O!sy/P!#4|/Q2P!v_%1T!v:$PQ!#]v%!s%28!v9$!s$+S2QO2S2Rg01:^S2Sg01<MS2Tf0!sD%!{I&!tk$g01>6S2VQ2PQ!s]%WQ1U!tR$g01>VS2XQ1Eg01>oS2Yg01@ZS2Z!u5&BDS2!u,$\!zM%1W!u'$!uT$O2S2]!uz-V!s>&!t4$!t1&!uL%!s=&UO2S2^g01CoS2_p,2rc!sl%`!{1%S2a!|~'O2i2N1!#aY$NO2Q1BQ!xR@2HQ2IQ!x'+\O3S2bQ2Lff!w~$!wt4ff\!wt$!tj+O!s`/c!wj2c!wj0c!uW%!w'0!ut$!s?%S2d!us%!uD/!u?%!{{&dfcff!{{%e!{{,ffd!{{%b!{{0a!{{/!uvK^O3S2eQ2Lfh!uv9h!}z$!uv6!s`$f!uv2f!uv0f!uv;!s?%S2g!uv5!u-J_O3S2hQ2Lfi!|~-!y:$i!u82i!#3l$!u8$1!u8/!sj$j!u82j!u80j!u8&SQ2Tf!|_&k!uD3!sK%S2l!|<'Q!|7$Q2YQ2Z!tA%!|$$m!|$21!{:%n!st1!ts&!|$5!s=$kO2Q!{x0o!{x'p!v`,!yR$hfgfj!yR%i!yR,jfh!yR%f!yR0e!yR-!wDFaO3Q2Lfk!wA-3O2S2q!wA2lfb!wA+4!wA/bO3S2r!wA2r!wA0r!wA/4!wA%s!wA3!sK%S2t!wA84!wA+u!wA24!v[%v!wA34!wA9!s=$sO2S2w!wD1x!wD'y!z~3!uv$mfc!uv+5!uv/cO3S2z!uv2z!uv0z!uv/!#tt$2{!uv3!sK%S2|!uv85!uv+}!uv25!u5%~!uv35!uv/S30!uy,!s@${O2S31!uy03!un&S33!z=0lfkfn!z=%m!z=,nfl!z=%j!z=0i!z=2!v[$ofe!v[+7!v[/eO3S34!v[2!sC'fO3S35!vh/35!vC%36!vk&8!vk$37!vk2!sN&!vh88!vh'38!vh28!u|%9!vh38!y`98O1Q!tH$!vb0:!vb';!y[-!uN1gO3S3<!uN0<!y8/9!uK%=!uK3!sK%S3>!uN89!uN+?!uN29!th%@!uN39!uN99O1Q!tK$!uN0A!uN'B!y0-pfofr!y0%q!y0,rfp!y0%n!y00m!y0/!v01iO3S3C!|B0!sA'jO3S3D!v=/<!v=%E!v=3!sK%S3F!v=8<!v=&!v:2<!uT%G!v:3<!v:9<O1Q!tH$!v:0H!v:'I!x`/!u;-kO3S3J!u;/=!u;%K!u;3!sK%S3L!u;8=!u;9=!tU%M!u;3=!u;9=O1Q!tH$!u;0N!u;'O!xM+tfsfv!xM%u!xM,vft!xM%r!xM0q!xM2!uu-mO3S3P!uu/?!uu%Q!uu2!sX+nO3S3R!v&&S!v&8@!v&9@!uD%T!v&3@!v&9!s=$!ta$@!ta%U!v63!#Ou%S3W!t{;oO3!#3u<A!tu+S3X!tx0A!t-%Y!tx3A!tx9A!tx+A!tx%Z!tx3[!tx'\!x-&xfwfz!x-%y!x-,zfx!x-%v!x-0u!#7_4!uZ-q!uZ?D!wQ9D!te%!#JM3D!uW9D!uW+D!tY$!uT2^!uT'_!tM3E!w%-`!tP0E!sm$!tM2E!tM9E!tM+E!tM5!tH%a!vv&|f{f~!vv%}!vv,~f|!vv%z!vv0y!vv-!u+/G!u+&S3bO1S3c!u/0H!u/7H!u/9H!u/+H!u/%S3d!u25e!t-0I!t-7I!t-9I!t-+I!t-'f!t-1!v5%p+01Ap+01@p+01C!v>$p+01B!vA+!s>$!sM$!vG%~!vG0}!z?/!tw'K!tw7L!tw9L!tw+L!|0%g!x33!so3M!so9M!so+M!xy5!uc,Ep+01Dp+01G!uc+F!uc0G!sM$!uc$!v2%!uf-!v9$!}&8NfO!tf9P!tf+P!wP'h!ti/g01EX!s4&!ua$T!#VX9!s%Tg01GIS3iQ!s%812Q!sA;!sS6!$7+$3jO1S3k!u>$1S3l!s/%!s$,S3m!s93!s$U!#3H0nQ1T!s8,!v9k!ue@!u:fS3oO2!xJ$GnS3pp+01K!|R$f|fRfgftfNO7Q1Tg01IoS3q!#eo$!yF$RO!#H9+!},%3!sq&K]S3rQ1=Q1Z!}Y%!#kF-y!#38$sO2S3t!sK$!zY%!{9$Mf0O2!{H,M!{>%2S3u!sj0z!#3~&vO3i2O1gpB012OQ3rQ1@!se,L!{l%2Q!t<%w!sC$EQ1@f0Q!sa%P1z!sa$Pg01L;S3xQ1@Q3wO2!sh'Q3t!uI$LU!sw,Q3s!t8$!#RZ&RQ2GfSO2S3y!s;'g01NG!#`g%i2Q1o!t4$Qg01N\S3z!#\h&E!sk2TO2S3{Q2MO3i2R1x!s\$RfSQ3x!sP+3yO2O4!#Sx:!uh%3Q2!ty$LO1O6fOO6O4O!uF$JfpO6!w80!sN$JO2Q3wO3Q!ti,D!tl0!t;=D!t;+NO1O6S3|!#[a+TQ3q!#o~$!wX'N!td%!#4a&J!|I%}O!#Kt-}Q27g0!sr$~Q1<!#4~+!#8o%O1S40O2Q2^O2!sZ$UQ40!y#%!#^T&fT!wg$?Q1v!s+$!uC03|!w4&UO2S41!tz/UO1Q!t\6!#by$!{]&U!#5}'U!t^%S42!tW+!sR'!t[-Kg01OVS43!voJCO3S44!vr&MO1O6Q3{O3S45!tv,T!vr/!|3$KO2S46!vu&I!te%7!u?/47Q27Q1vO1S48!uC+T!uC+T!uC'9!vt,8O2S4:!|x$4;fP!|m,!}E&c!#4U/!#6y%4<O1S4!#KH$4>!}g$!sN2!$GR'4?O1S4@O1S4!#EL$4B!~9'Q!$'7%!w]+1[f0!yL04!#O8/4C!t}$Q!wR$!u&%!~7%!~r-!ue&O!w22D!t<8!t?%1[Q!u:%4Bf{!v#%E!z|24F!tV0F!tV;!#wa&!wg$!#wd,!s6&2!zF3!tQ$!z2/O!}'0O2Q!tY5G!tY0G!tY4fm!tB,!#y8%!#7O-E!uf0|!uf%HO2S4I!#7O2P!#7O0Pp+01!v#$!sg-}!{n&!uO-X!uO2X!uO2G!uO$!sk/~!x~&!u^%M!u^%J!u^0JQ!{8-X!{8+!#sv$!us,i2S2HGpB112S!#8~$S4K!uK0OQ4I!uL/Op!#B?%4HO2O3S4L!#3]%2!$J?$!#~e4p+01Rf0O2S4Mf1O!#~k61!#~kCS4N!#~n>p+01Sf0O2f2!t#%p!#6{%!#~t$!sE$!wi'1!#~z-!wK'Z!wK2Z!wK2IO3S4O!wN1p!#G~$!wQ&f2!tv%!#sp/4P!wN/Z!wN+Z!~9%Q!wQ0T4Hupd!th$Ti2U3Hat!s3$U!w`$LS4R!v};Q!v}%SQ2!v~4m!#t[$O1S4TO2S4U!ve=4M!x3$!v]'M!s\%V!v`+R!xn$!#tB%4W!so,@!s%/g01P1S4Xg01PQS4Yg01Q=S4Zg01QiS4[!sI%RRS4\!sW$uO2S4]Q!s?'S;S4^!s1&dS4_Q1@Q4BO2S4`Q!sX&rQ1s!tR%aO3!s;'sO2S4bO3S4cO3g01TMS4dO2Q4XQ4YQ4Z!t/%!sT'vO2S4e!s:'^!s+$!t-+tO2S4fO3S4gQ!sy%hO3Q4dO2g01U9S4iQ4YO1O3O3S4jQ1o!s5$g01UYS4k!sr$k!u8%V7S4lQ1@f4O2S4mf2g01VUS4nQ1@O1O4S4of1!sT%Q!sO%5O2S4pf3Q!sJ-qO4S4rg01W3S4s!s=$g01WQS4tg01X5S4u!s;'X`S4vg01Y?S4wQ4wg01Y_S4xg01Z?S4yQ!sQ&Q4vQ!sG$Q!sB%cS4z!u%%[NS4{!u}$3O2S4|g01\1S4}g01\XS4~!ty$!sG%!#:R%2S50!s9&!#;8&2S51O3S52O4g01];S53O7S5!s3$[S55Q4wO1Q4t!t]7Q!tt9Q!to$Q!tO%51g01^=S56Q1@!#]J$57O3S58Q4}!tZ&4?O2S59O4Q!tK%:Q!tFAg01^`S5;!tbU!tT%1UO2S5<!tO,14O2S5=!tO&!siB=g01_DS5>!st'cQ!#OM'!#>w$!}D$5!uK$@!sz&O7S5A!uM+!u1W4|!t~$~!vy-2!s/'!tV$4>O2S5Bg01_kS5C!s?-BO2S5DQ5=!{n$5EO3S5FQ5BO3S5G!uk'!tbX!tM%G!v$,14O1S5HO2S5IO3!u$,50Q59O3S5J!w'I!wc$5I!y%+KO7O7O8O8O8g01`N!sb,xO2S5Lg01a0f0f2Q3xg01abS5Mg01bBS5NO2Q1EQ!s6%bf0f2O2Q5NO3dg01cN!y#%f1O3O4S5Oi2V4__ffpB212Vi2W8__varmap!s8$Wi2X5__wit!s5$Xi2Y4__x1pB012Yi2Z4__x!#Aj$Zi2[4__x3!s4$[i2\4__x4!s4$\i2]4__x5!s4$]Q!#7>0Q1Tf0Q1[f1f2O2S5PO2S5Q!#:F$f!#bI$S5Rf5O2S5SQ1DQ!$B?&5?O!sW$!#f_$Tf3!#;o'f4!sU%U!#@+/6O2S5VO2S5WO2S5X!yZ&Y!#;^-5YQ5HO2!sj%7O2S5ZO!#H1&!xW%[!#DU$!$@+512Y!s+$Z!s+$[!s+$\!s+$]f0Q4Qp+01AQ4O!#<`&!#=t$f7fJfxO8S5\i2^7__arith!w6$^!#>E+Y!#>E1Y!#>E1H!#Bj2p+01@!#>B$S5]Q27Q2!}^$^O2S5_!ui0_!#>I-Y!#>I'Y!#@o%5`!#>I'e!x/$T!s+$!#Sj$f1frfqO8!s9$Sp+01Mfsf2O7i2_1H!s<$_!#Aw$!#FI,2!#FI'4IQ4KQ!#C1+2Q!#?264SQ22!#>~2l!#>~'5aO2S5b!#>~@2Q4VO3Q!#>\;Q!#;w+Q4rQ!#:m%!#8Y:54!#7[AQ!#7}CQ!#5xm5F!#4B,!#Ny$jO1S5c!v>%dO2S5eO3S5f!#5VefQ!#5C&!#55+!#4`-Q5LQ5O!#3X$!#3L$!#3C$!#3;$!#33$!#3'$!~{%!~s95QQ5SQ!~:15XQ!uB%g!z~0g!}i%!}`$!}UYQ5\!}#:!|I&2O1S5hO2S5i!tI0i!|I%!|1Y!|+,n2001000010211000!s'$Q3ufLO6Q46f0O6O4Q1DQ45Q4;O2eQ!#Ye1H!xX%jO2S5kg01cmS5l!sB/O6O4g01eWS5m!tR$Q44!#Vf%5kO1O4Q1=Q!#_9$!#Mf%f0O2S5nO2i2`1q!t{$`!#Ph-!#iq%Mp!#]/&OO3S5of0O2Q5n!|u&`Q43Q2@Q5oO!$Ef$AQ5o!#j?%N!#j?/O!ss$!#PK'K!#4&$p!#jB-J!u[%qO3S5rO2S5s!sy$BQ5rO1S5t!s4$CQ5oQ!sE%u!s7$D!s7,vQ2E!s4,wO2S5xO2S5yO2S5zO2fkQ43Q5sQ5zg01g!sR%oQ5r!#<V$iHg01k2!uC$O2f0g01lYQ5o!uC%5pQ5q!#[d/EO3S5{fkf1fgO8O6!t'$tQ5yg01n^!uk+!sa'!sQ&cO8!sO$uQ5x!$Wg&!$W{;1Q1Q!wO&!sr%p+01QO3S5|!$X8,!x8$}O3g020gS5~!st$!x8%:g022OS60!sl&R!sg$p+01TO3S61!x=$60!s7$f0O2O3!$jh$3xQ1:!s?&U!t5$=f!#`g%!yA%f0O1!sL0SQ55Q1=!#U=$n10112Q00021012200i2a2q0!sb$aQ5~!tk%Q!tf+!ta$P!sn$O3S62!tf-S!tf%!z-&1>Q3r!tD,Tg024:S63!#P,%64Q1:!#8n-4XQ1gg025dS65!u'$!s8$Q65!tK,S!v8+UO3S66g027LS67!$=C$!sY2!sE$96S68!sE2!#RW'!#G[%!s=1l!s=265Q1kg02:_S69!sB,i!u+$O3O3O3S6:O3S6;O3O3!tQ/!wZ%63!tN'S6<!sE6!u4+S6=!sE6!u4,6:!t='>O3i2b1b!wl$b!w-1Q6!#d}%S6?!w%7Q!tS-!w,$!u-&6>O3!sv9!$uo%S6@!svB=!t#2!t~&!t%0x!sd35Q64!s40?!s40@!s4+4T!s/&5a!wa/Q69!#?h&!w\1!s$&2!xz$1!u=+f!s1+1O6!sB'7!sB,7!sB33!sB,3!sB+!#@g-iQ!}U&!#XT$!}U&S6A!#9z$MQ1>Q6A!#@|%2F!sJ%4f3fpf2O5!$M&R5!#mR'U!$J27!s@$f5!#Dw'!$J5/5O3S6B!$=306B!#<9-6B!#I`$6C!$J84!sB&Q!}4%D!$M05O!$OIS6!uE+V!uE+S6E!uH3V!%1Z$!uH56O3S6F!w7%G!uK-FO2S6H!uN-F!u2%!uK5F!uK/I!uK6g02<QS6J!#43%T!#48'V!$#J'U!#<1/V!sM$O2S6K!#<4%R!|O%L!#<4-QO1O1S6MO3f6f5O4!$P#N8O3S6N!vW&X!xv<Xf8!vT9!sf$O!xv2O!xv0O!vN;O!$%>,!$P&U9O3S6P!u1&YO1O6S6QQ!$O~2!sC$f9!u4+!$P%/!si$R!u42R!u40!$9_$Q!$Ou3!s?'!u4%!$NT+!xL+Xp+01Wp+01Z!xL+Y!xL0Z!w:%2S6S!xL&V!xL%T!xL/!#u>$3f:f9!xI$!v8F;O3S6U!v8&[!xC%q!v55\f<!v5+!$Nu/<O3S6V!v52V!v50V!v5&!$Ni2!s?'!v5%!$ME7p+01]f=O2S6W!tL&!$MK/=O3S6X!tL2X!tL0X!tL&!$M?2!s?'!tL$!$Kp'!wY+\!v-$p+01^!wY+]!wY0^!sM$!#F2'ZO!$1K1!#SI$3f>f=!wS+!uJ'_!$wq$!uG$!$L7/?O3S6Y!$L79@O3S6Z!uT0Z!u;%!$L$3!s?'!uT%!$Jb<AO3S6[!sy0[!sy&!$JV2!s?'!sy%B!vM1`!uL$p+01b!vM+a!vM0b!sM$!vM+^!vM3]!vM&BfA!vM%!tw1CO3S6\O2S6]!tz,!sD+DO3S6^!u/&!$IH2!s?'!u/%!$H&:EO3S6_!si&!$Gv2!s?'!si%O!up/dp+01cp+01f!up+e!up0f!sM$!up+b!up3!$`4%fFfE!up+!tg-GO3S6`!tg&Q!tg2!sL+H!$B7/!$E;<IO3S6a!sQ/\!uB,hp+01gp+01j!uB+i!uB0j!sM$!uB+f!uB3!$[|%fJfI!{[/!tO-K!tw1_Q1DQ3`Q3a!tU,lp+0!su%n!tU+m!tU0n!sM$O2S6b!tX&j!#5e$c!t[/i!#;3$dO3fNfM!t^$3cQ3eQ3pp+021fQfPfIp+01NfOfEO7Q!#UU$IO!$5P&I!}R/Q!$5M&2>P!uO$=fR!v,%3S6eg02>dQ1=!#Mr&=O1Q1K!sH'6!s^$?<S6fQ6eQ2XQ6eO1O2Q6f!sq&S!u$%3S6g!sE$gO1!v0+22!t~$p+024!v0'23!v0/!s9%!#|m'20!w_3o!w_&TfS!w_+=fT!vY%3S6h!#_{$!w@$!u9'!#Q+80Q1Qp+026!#Pr,U!#4`$!#9eD1O3S6i!#9e$27!$ac,O!sh+!#5z%28f!}_$!wN$P!wN/2O3S6!$e{%!#3'03O3S6kO2S6l!|T34O3S6m!z8$S6n!#cl%R!y7%oO2Q6DQ!$1$0!$,Z$6F!#5>/2;p+02:p+02=!wO+<!wO0=!sM$!wO+9!wO22!$\Y$6pO3f7f\O4i2c4LRa'pB112ci2d4SaL!s4%di2e4Sa1!s4%ei2f4Sa0!s4%fi2g3C!s]&gi2h4Hr!s4&hi2i3H!s3&ii2j2a'pB012j!xD=!xf&!xG$5!xG-T!xGJ!}F%3S6q!xJ&6!xJ-N!xJ4!}i$m!xM+OO!#iG0mO3S6r!xP6!~Z$O3S6sO2!xP2!{K%3S6t!xS&u!xS&!#Fq%vO2!#4<4!|9%3S6w!#4B,!xv%S!xv+S!tl12!{&$x!~i&?\S6y!vs=22!vs&!%D7%!sN'!wN+f0!w0&\O2S6z!#Qj%Qf!wG&!ug%2S6{p+01f!#Ok%!sl&6{!sb&[!wl-!t-%!sb'oO2S6|!t>/!sC&f^O2S6}O3!{B,>!z}+@!{B+?!{B0!uu$>O2S6~!{E&!$^6$70!{H/!%B,%!xt$f_O4!%6]66|Q6z!u&9!%AF$!tr$]O2S71O3g02@8S72!sR,C!s1,;!%GV$f0f0!w7$!#\L6k1!#Ru$k!t4,1O2Q6}f0!vq&!s:%f^!tb&!s5$2f_!#^0$!s7'3f`!#n|%CfaQ1C!vZ,A!v=+!$Qg'2!$Qg/2!sg$A!~v+?!vW%3!vW/>!zh$74!vZ%9fbO!#vA$2Q6y!tP&4!#aH2!uE'5O2Q5!x=0B!tf+D!ta+C!ta0D!sM$!ta+@!#4Y2?!x7,:f1!x7$12ii2l3ar!#3X$l!tZ84O2S75Q75O!#Qr'29!ts$!~;&Q1Dg02@US76g02B>S7!tO$B!vI/9O2S78!#^N1Ck!$NF&!vH$9!#]Q12Cg02EVS7:p!#4v%!#_g1g02G@S7;!sE'!#_o3UO!#Zq/S7<!#Zp%4Q1DQ1@Q1YQ76Q!t~%DQ!#w9%!u+$Ep!#8G%!#J3$!s0$i!s?$g02HlS7!|i$E!$<p$2;Q2<!#L`%4!#nd,0!t+,BQ1[Q78!$Pn5!$RD0S7>!$2p$1gg02J\!%SD02!sM,?g02LDQ7!z9$!uZ/@O4!#G;&!tL+C!y:/:O2S7A!vH&!w<5DQ!w7%6!w75Q!w2%!%WZ$1Q!vm@E!vm0Fp+02<O2S7B!vp4FQ!vk%F!vk&<!vkDC!vk$AQ!vJ$!ug%!|8,!z-$!|=$E!|8+D!|80!xJ$CO2S7C!|;&A!|;3@!|;,!ui$7O4f!tO-EQ7B!v_<F!v_&8!v_<8!v_GH!v_0Ip!}y$2S7D!v_4I!v_&I!v_&?!v_DF!t#,Gp+02=O2!vk0!t\5I!t\0Jp!vB$2S7E!t\4J!t\&J!t\&@!t\DG!t#,Hp!#:2$!t\,!xG,!tx$!y_$I!xG+H!xG0!vC$GO2S7F!xG&E!xG3D!xG,?p!~A$4f0!uc3K!uc0Lp!#6W$S7G!uc4L!uc&L!uc&B!ucDJ!t#,Kp!#9;$S7H!uf-!$Lg$7G!tc$!}z&!ud&L!ud0M!sj$O2S7I!ud&!$PO$7J!ug/!#yE$7KO3S7Lf0!zt8!w#&!t^$!xI$MO3!{'&?!{'<?!{'-S7M!{-8!u-&!#xm/2O!t0%2S7N!u-&K!wl3J!wl%S7O!wP%f!#7-0!t~&!uw$!wd$OO3S7PQ7=Q7P!wP&E!wP$S7QO2S7RO2S7S!wY7Q7L!$PA$!{e-!$Q:/!#o+%2L!v/&>O1O2Q1:!wb,7L!wW/CO2S7T!w,5f0O1Q!vE;!u^'!v@/EO2S7U!un-!u73S7V!u:/Q7T!u;$S7W!u>$S7XO2S7Y!uD&bQ6yQ1?!$#T12G!y5%ZO2S7[Q1?Q5m!uA$!#J&-2CO3Q7J!$Xt&!#@U$KfnQ1vQ!$$%&!so%O6!sf&L!sf0BO3S7\!|`2J!#@9'H!zu%]Q48O4Q43!uL,!vg7!wV&M!z_2!vy%S7^O4Q7Yg02N2S7_!}'&!sp$7^Q7JQ7Kf6g02OaS7`p!|B%!#K]&!|R,p-!~r%!$2v1!$Hv7xO2S7a!s:1wO2S7b!$JO&2PFS7c!s1&o!s-%QP!$E]&7dQ4eO3S7!$Ib'!$K0%Q!sZ$Q7dQ4fO3S7fQ4c!uZ%g!#9,$Q!$J\$!$Ia&!$4c+!$IW+Q4mf2!$I-%6O2S7hO4S7if1Q4qO4S7j!$55B!$@<F0!$@<&7kQ!$G_^!$Ep-4!}s$l!t$+m!t$`4|g02QnS7n!$4i&=!s/'BQ!$Da%DQ5!$MF$7o!}Y$!tF%p!uHc5>Q!$IX+7q!sua=Q!u8,9Q7l!tw+!$9XC;!xL\1!t1&g02RUS7r!sX7f8O6!tS/!xTF!$IF$|Q50O3S7s!$JM&8O8S7t!$95$!$97Zi2m4__x6!s4$mi2n4__p!$F$$nS7u!~;92:!~e%!|5%v!#V\$f2Q1[f5Q!$Dj-4O2O2S7w!#TT$W!%q$%!sV&7Q1[f8f9!#lb&29!%ki$TQ1UQ1[f6f7O!$:41S7x!$:C7!$:IC!s+$m!s+$nS7yf0Q1Wp+02=Q5?O2!#X3/EO3S7zQ2Np+01WO1Q7U!sP%!#<n'Q7Nf1fFfrfzp!$3H%25O=!$;R$i2o4cstr!s4$oS7{!$km0T!#:[/Np+02!$mB'2!$ci$7|!$k&'S7}Q1bQ!&0?%8O1S7~O2S80!$k?+2S9S81!$eQ-2!$eQ$S82!s902O3S83O2!sQ'@!#7k+Q4>O3S84!s>45dO3S85O2S86g02S`S87Q82Q83Q84Q85g02THS88!$a-$!t=%O1Q27!sp%O!$az$?g02TmS89!t-+!#yW$!u[%!%`0&1f0O3g02UJ!s1$2O3i2p1y!u^$p!s+$RS8:!uC&!tp+!$<j%!#CY,8;Q21Q4>!sA&4>O2S8<O<Q!tu?!t#58;Q22Q5d!sm&5dO2S8=O<!$sk$nO4Q86Q!#;]$J!#;]1!x5$g02UmS8>Q7zQ2QfF!#``+QO2S8?!s4'!#_y0FO3S8!$XQ%8A!{c'Q8>!zN&XO!%$f&!sd%!s;'O2Q!sy0!s>$Z!sS&!|R1g02V^S8B!yl$eO2S8C!%+\%1!uZ$!#v$&1eO2!s?'f!si'S8E!s/'F!sN'!s\$Gg02WFS8Hg02WbS8I!t,%f1O3pB0000i2q2H!&9#$qS8JQ8GQ8H!si'fO2S8K!~#-qS8LQ!tr%!{X%MQ!tg+7~!tg+!{o%!t^%N!s/'O!t&&!tR%7~!tR,!tL'P!tL080O2S8Q!tL1Rg02XFS8S!vj&]!vj&S8T!%3K%1@Q2Q!$-F$8UO1S8V!s<'!sW$^!#dt$1]Q2Qg02XgS8W!sA-!w^%!wr,!s:,O3!u?'Xg02YDS8Y!sJ2S8Z!%1V&!s4$[Q!#z}+!sv'_!sR+\O2S8]Q1WQ8\!x}0S8^g02YkS8_!s[4`Q1W!uU&2S8a!t/$!s7$!t/+`!sR+b!zM%8b!sT$!t+,cg02ZRS8d!sX4eQ8U!vK&!v3+aO!%1$,!si'fg02[8S8g!sK2S8h!si,!ta+b!sD+i!s8,!ss,jg02[^S8kg02\:S8l!s]4meS8nQ8mQ8S!}L0QO3S8o!tm%!xU,!sG-RO3S8p!x^+Q8WQ8p!xR-!s3&S8q!xN,Q8Y!s>'Q!x13!t%-SO3S8!%TI%8s!{`%8s!x70Q8_Q!sI&Q!wr3!sp-TO3S8!#m:%8u!w{&u!w{0Q8dQ!sI&!wi1!sm-!{W$v!wr3Q8gQ!s<'!w`0!s`-VO3S8!#n-$S8xQ8w!sc,kQ8lQ!sB+yeQ8yf4Q3xg02]iS8zg02^OS8{!{['!vR$eS8|O1S8}!v[<WO3S8~!s|%90!v[%90!sh&S91f;Q!si$92!|Q6j!y-'93!s`&!#}V$O2f2Q8HQ8Gf@f0f1!#<z%2S94Q8GQ8QpB1!s5$5fAQ3xQ8zQ!u/%1d!u/%DeS96O1S97Q8Nf5!sr&E!sr18!sr$K!sr'9fFQ!s[%:Q8Ep-0!#Bx81!#NG8g02_0S9;!#N80~O2S9<!s:1}O2S9=!s:1|O2S9>!s:1{O2S9?!s:1zO2S9@!#NO&!#O9%Q4f!$q+$9AO!$Co,!#P%,!$qe$_!si$c!&P3$2!sY&B!#OD3!t8$2!$C9$9C!sE39<O3S9D!s=4>O3S9E!s=&!tq+!u,&yO2S9F!sZ37aO3S9G!sQ'eQ4gO3S9H!u;/!#Pe%O2S9I!#RP%9IQ!$sV-9J!#Px8!s+/lQ1@f;O2S9Kf7!$s/+f<!s2-2!sS09O2S9Lf5!$s\,9MO4f1!t,<<O2S9Nf8!sy-4!s2-3!sS0:O2S9Of6!sG,O4O4!#R\C!$q=92_\S9P!#MiU7Q7nQ5<!#L\&6S9Q!#MLH!$tk%jO2S9R!#Ol,!#Qr$7!$u3,!%`I$9SO3S9T!s>-4O1S9UO2S9V!#PE'O8!#QFC!s=9!u,K7l!tz<16O2S9WO3!#UH&@O2S9X!tj-S9Y!$ugC2`@S9Z!wPV0!wP$B!$qLH!sS%e!th'7S9[!#Tw_9V!xv0S9\!#X,a!#Un0!#Wg,9]!#UqY!#U?9>O6!zgHiQ4?O1S9^O2S9_Q4}!$he%3oO2!ve-`!una~!yz&!yh&5O2S9a!$h`$9_!uy+b!wraX!wr2c!#[Ye!#]p+9d!uyf9RQ57!un&a!#[YI!ttA9!yh,7lQ9R!#\Xb!ye:?!yeC51Q5>Q!%#5,!#6,I!u0%s!$n_&g02`d!sv$!$p'$dO2Q19!#3r,O8O8S9e!#\g&!s7'f!#\t\!#\l&r4__x!$lP$ri2s4__x!$lo$si2t4__x9!s4$ti2u5__x1!#O8$ui2v!s5$!#]N$vi2w!s5$!#B&$w!s+$ni2x4__p!s:%x!#AwM8Ug02aGS9g!#Jg%9h!#F]$f6!#Ig'!#<N$if8!#IU,!sM19if:!sC-!#Yz&f3Q4>!$81&f3Q5dO3O2S9!$9g$@f:!$6W%!s3$4Q1[f7Q5W!#^p%fAQ1Tf>!#3-$!$7|%f:f<O2!$M;$!s[$?!#QY$9k!#_f%<!sP+>Q2Q!sQ0=!s<$f!&AN&fHQ1Wf!#^`$!s['Q1[f<f=O2!$sC$!#T-+!s+/S9l!s;5!s+J!#`RH!&[D$s!s+$!%;[$u!s+$v!s+$w!s+$n!s+$xS9m!$M&&p+02XO2Q3n!#LB2`O3S9n!#L+%!#QH%22!#Iv'o!%W[,!#J=&!sE+Q2VQ!sb&S9p!$<%$!sF&O1!s@$!sU,6p+02j!t@%2!t]$!#[y%f!sD1hO2f>fDfLf_p!$n]&Pp!$l>&Rp!$]L&bp!$Jx%2POJ!#b^&y6__sat5!s6$yi2z!s6%4!s6$zi2{2z!%%_${i2|!sB%3!s6$|i2}!s6%2!s6$}!sL'~2H0!s2$~i302H6pB21!%zn'!#cS'ap+02_!#cS']O1!y=/ei313H1!sn$31i322H9!s2$2i332H8!s2$3i342H7!s2$!t~$30i352H!uB$35i362H!s>%6i372H!u-$37i382H!u&$38i392H1!s2$!t-$2~!s+$_!uH-|!s+$z!s+$yi3:!uj%!uL%:i3;!s6%!tT%;!sL$oi3<5Hoff!u5%<!uq&7!%G}%!uV$!#x|%7KO2S9q!#x;+!$#;$9rO6S9s!#g30q!sn&!#g3,DO2S9tQ27g02adS9u!#w{;N!#w{%@!$#\;@!$/a21!#Fm$vQ7|!~/%7}Q9tO!%T5'!%Oo+7TQ!%/<02;!#LV$wO2S9x!sL$!u4$9v!%Q,,!#i7%9y!#35'9y!%S%$9z!t7/PQ1q!#gm%!uz+9tQ5!&54%!s4%!tN2<!tN%{!#jK19|!t:,|!t:&!uK++01nQ1!#iz&!%O4$S9~!%O7-2E!t73=!t7$:0O2S:1!%O:12!%O:02Pp+02FO2S:!%2d22>!sm%3O2O3S:4!#~&%Q!#~&/GO3S:!$'t,Qf1!uU+M!#Re$8O4S:6!%##1f3!tK+SO3!ta$!sg%!$wz/S:7!$x`1f4!t4$p!#[S$!$xZ+2T!s^18!%2'2iQ23f5p+02Rp!#[I$!$pP+2!&z&$:9!sf&MS::!{A3Up!$0M%:;!xT/:;!vT3CO2S:<O2S:=O2S:>!v'&Q!xZ$:?!xZ+:?!xZ%:@Q:!zX$i3=3HmcpB113=i3>3Hpw!s3$>i3?5Hcon!sB%?i3@2WI!s2$@!t~$!%RG&:A!xX0OQ:!%]g%7UQ:!#Vo$:B!x5&P!x50FO3!y%-!yn&FQ!xj$!x='L!x=-C!x=2!sX&H!v'3@!yY%DO2S:Ep!$-j&R!x`0R!x$1F!x`2!t%&I!t%3AO2S:GO2S:HO2S:Ip!yf3!y-%!yf2J!y-7!t1&J!t13BO2S:!xb$LO2S:Mp!z93!yT%!z9/MS:N!%V=E2V!z0%O!|=$!%U`+S:P!%Uc92Wf!%Uc02R!$5L$!sE'!tX'1!tZ/Q!x\&W!x\0MO3S:R!x_,W!uw&M!uw3E!x,%S!xt&!%Ug$!xq&T!|03Xp+02NO2S:U!|00U!s|3F!s|%VO2S:WQ27f!$/@$:X!|&,X!|&&YQ:!#fZ&!{S'T!s+$!%V@&:Z!w$5:9!%V4$!%Up+S:[!vu5:O!%Us-!}W$1S:\!vp+Vp!yU&!tk$]!sr,^!vs&V!vs0LO3S:_!v,,V!vs&L!uu3D!uu%`!s,%a!vJ%!vr%b!#IK/!#_u%;Q4b!#bJ,bQ4f!#`D'!#`8+S:c!#`62lQ1@f!t3$df1!#_O,:e!%@4C!#O<9k!#O?:4O6S:fO7S:g!#Np'!#ZFV!$+V+BO3S:h!%O224|!$1?60O3S:iO3O3S:j!sa&k!#Qw&!u$:5O6S:l!#^R$!#OVIn!#N76DQ2:!w'%m!{w+f1!#}J$:n!{j%f1!xr/f2!xh%oO2S:p!sP&qO2f4!#KP,!#Jc0!#J#%f!#F/,:W!s`&r!#Ew$:UO2!$+@%FQ5?O2S:s!s3%:Up+02>O!#Gt$^!}m3!sY$MO2S:!#@M$S:u!t1'tQ:SO2S:v!s?&w!}W,w!}W&xQ:tO!%@L&3@!v@$!%@R+2P!#<a$7p+026f3O9!sM$=!s+$>!s+$?!s_-Sp!$AM&4frf2fpflfkO;!sB$!%J'02!%J'$S:y!#A@%:1Q:AQ:BQ:CQ:FQ:JQ!#7-+2Q!#3+:2O2Q!%Iv+S:z!#3+82Q!~u$!~b/{!~b+!~R%:aQ5h!}~+|!y:0!}P-!}1E!|Ob!|A/:jQ5eO3S:}!{r'!{Wf!{M+!{C%:p!$,-$:~!{#V!s`$;0!{#-!zrA!zX%:v!w1$S;1!zM+;1!zM%;2!zM~!zM5!%HL9!|o+7TQ27Q9uQ7^!#L#$Q1[Q9x!$1b/;3!u<,3!u<&4Q7T!u<$Q7IfpO6Q9qQ9rO6O:Q43Q7VQ7X!wT$Y!{H$!#@X'p+02OQ7RO2!s;+!$Mm-O!$Mm/Pp!#=D$!#Cc-O!$Mj,!%nd$3S;5!wv'!$Mk%!&&z$2O2S;6O2S;7f0O4i3A1l!vY$A!tb$>Q5MQ1>g02cPS;8Q7Q!vj$!#V0$!$Rd&!$O@&O1!s7'Q7QO2n!vr%0020!vl$>!u<&;5Q;7!u]&Pf0O2S;9O4i3B1m!tH$Bg02e<f1p!$WH%!$v\%@!s8'3S;:Q2XQ;:O!$v{,@f!tb$>O3S;;!sE$;!vV2P!vV0!u?$O!#LR0!vV/!&8E$;<O!%\C&!s]-GO!vb03O2S;=!#Du'Q!vR%Q;8!#>x%G!sh$\Q;=O2S;>O2S;?!tL&p!#SD$=!t`/!ve+QQ;?!ve3O2!$}%+!#N:$?O3S;@!#S6$p+02!#:m$!$T80S!uq0Tp+02R!uq+P!z~%A!ut/O!ut%BO3S;C!uw0!sc$JO2S;!$]$$S;E!$Xh-T!us3J!$T?$;F!tC&!uO%!uW%!tW'S;GO1S;H!s='Q;F!un7i3C3Hk'pB113Ci3D2k'!yG$!&|m+!uv$!#<-'@!&xl&6y!${\$2QQ1=!zD'!uM$;E!x2%p!#JD%;IO2S;J!uC4!$nU$RO2Q!tt,f0!ts7pB0122Q3rQ5MQ5NQ5M!t?,!t#3f0Q;HQ;G!sl:b!#XS+!#SZ%p+02!tp$KQ:HO2S;!'Nf$E!sL&!s%%;D!#?8$;MQ:K!xT3N!#Xr-!s:&OO!$t_$P!$>C%O!$>C1O!sM%P!#Aa&@!#F+&!#F#1!#Eu$l!zX$O2S;Q!#}@-!#D\E!#;3$hQ:iO3S;RQ51O3!#o6+:j!$Nh$!#o6&!#lKJ!u+,!vF1f0!vE$!#CR%!uX$SO2!%$>&!&+~,;SO2S;T!sB%!#>x%!#g@/!vn+QO1p+02CQ:;O!#cN$^!#`B$!x-/QO2S;Ufv!&7@'!x#,K!t`%:G!w|+O!#9d&;!wS2VO3!{=$@Q;NQ1@!~L0TQ2!$\f$!~,+P!~,%W!#4{':;!#4o,p!#X<%;XO2S;Y!#YB&p+02R!{S&!s3$!u~$!%;%$!z_%P!tQ$!#R?2TQ;GO2S;[!tH$!#NW+!#3Z%\O3S;]!#:x7!&|z&!tr+!v,%<!v,+!&}/&!u@$;Yf0!tW%3Ag02e\!$[<%SQ;JQ!tL0!$GS$!s7&lQ;GO!'Oh-Q;Z!s61!ui%V!t`$!t=$!sB4W!v2$!sB9X!sc$!sB9Y!sc$!sB9Z!sc$!sB9!uC$Y!sB9\!sc$!sB9]!sc$!sB9!xe$\!sB9_!sc$!sB9`!sc$!sB9!#k>&!sB7b!sc$!sB9c!sc$!sB9d!sc$!sB9e!sc$!sB9f!sc$!sB9g!sc$!sB9h!sc$!sB9!{F$g!sB9!#p<&!sB7!{f$i!sB1m!sB&l!sc$!sB%!sV'm!s[$O2O!'Q9$!'Vp-!s7$!'Vi-!s7$!'Vb-!s7$!'V[-!s7$!'VT-!s7$!'VM-!s7$:!&4I+!'T`$;!s7,:!s7$<!s7,;!s7$!'V1-!s7$!'V&-!s7$!'U{-!s7$!'Ut-!s7$!'Un-!s7$!'Uh-!s7$!'Ub-!s7$!'U\-!s7$!'UV-!s7$!'UP-!s7$!'UJ-!s7$!'UD-!s7$!'U>-!s7$!'U8-!s7$!'U3-!s7$!&7s2S;^Q;\!#R$&M!#?S'p!#5l$!#6X'!xT&Uf!%d^$!#6K$O!$TM%:LO2!#8h,\Q;IO2Q:L!#8?'!s<&XO2!#8G'!s|%!#C,-Vp!$Z,$S;_!#881DO2!#C4'V!tX&!#]z'!t`&!#8/'f:p!$|g$!#>25lQ1@!#c}$!#\sW!$0=B4}Q4|!$0=&;`!$5aC!$,F0S;a!#T-';a!#S2B!vu$DQ1VQ1Wf0!$#M'DQ!'H>&5?O2S;bO2S;c!#Ry-!#DF$Dp!#rt$!#RC&!#Ed,C!#Ed'C!#Ed%eO2Q:=f0O6!sU$_p!#o1&9O!x$$7!#:>$3x!$\\$gKQ;^O1O2Q8kO;!#IL4;NO1Q;BO3Q;JQ;]O4e!#<u+H!#H=$6!sx$O6Q;A!tE,Q;8p!#K;&QO2g02i!#Hj$!sP$!#kM$8O6pB013Cf4f0f3!%t_%k!#?B$XQ;@O1g02jhS;dQ5M!#Ij+HQ7wO2S;ep+02PO2S;fg02kDS;g!|''E!#n7%!s]/!#m1/f5O2O2S;hO2S;if0O2Q;g!#F#%O!#H,/!&-k%2kdS;jf0g02lBS;k!{r$!$&7,IO3S;lQ!sw%mQ1[Q;l!#Gl%n!x]$!t,+b!#D^&D!tp'k!$`V$!sI$!$Y&'f2f1O3O1S;o!$/q%!s@+1f0!&i8$!se'2!|7$!t0%1000S;pQ;o!sF,3f2!sF0g02l_!tC%f0!#WE'0012!s-%!$34$!$b&&;q!u$&;p!zU$!s+%RS;rf0Q;mQ;nQ!$e-1O!#yw$;s!s902O3S;tO!$e-3OO!$e-%;u!s>45dO3S;vO2S;wQ87Q;sQ;tQ;uQ;v!$c,EO!sp-!$d--!#Fd%x!$d-%!$c{I!st/;x!$c{%!$cp'24O4S;yQ;w!#LV%PO!#LV0!#L}%zQ8>!yP0KO3S;{Q2QfLO3S;|Q!$cy:!sE$}!$S`%!xW'~!$cy+!$^4'<!%X%'!s>'!$c|-8b!$490S<1Q8CQ8FQ8JQ8LQ!$`X'!$\W'!$`?1bO!$`?+!$],+!$[c&O2Q8i!$Z[0!sG1Q!$_m7c!u3+2O2Q1WQ<2!$V|&<!sq+_!sS2Q!$_W7d!sq+4O2Q1TQ<4!$ZZ3!sP1!$_L5eO!$_L3Q!$_D'e!s^4!tK+f!tK+5!s8,!sh,kQ!$_4'!sP,6eQ<6Q8S!$[^+!w7'8w!w00!$[>%O2Q8x!$^^1w!vz+91!vM,!$Zq%!$^'>XO3S<7!tX&8!vO&8!vO4!sI&!$^';YO3S<9!vQ7!s<'!$^':ZO3S<:!tO&;Q<:!vL2!sB+<eQ<<Q!$][=[O3S<=!sT&>!y]&>!vQ'!$]Q7n!wK+!']O$Q<?!sV&!$]Q$94Q99Q97Q8EQ!#U@+!%'<-hQ!&ME7g!$Z%,bO3O3S<@!%&91!%&;:!#w$$f2Q4mO4f1Q!#X80!$SA9!$V6V!$Q7$!$|y&O6S<A!$HWB!$Jw,!tAW:j!#Yh+4|Q7oO3S<!$S5&O6!$G>V!w]0!#;f&2O3Q!$E]'<!$qm%f4O2S<!%c8&!%7f$!#>P,3O2S<EO2S<!&\j$f2!#?N$<G!ss-!s+2!$Bc7f0!ys%23!#ZO$YfM!ze0aO3S<H!%aL$W!#Ag%!#Zh$!$<^$!$?4%!s+$~p!$?$$!$pX'1[Q<=!u-0G!#Gz$!s@5p!#YK$!s$$3O1e!sq$!$>/$!$>A$!$>S$!$>}%!s+$!$>}$!$=w$!$=m$!$?U$!$>_G!s+$o!sV$<!#]7%_Q!#?j%jQ5NQ!#Al4HO3S<I!w-&J!u9$IQ:DO2S<K!#Al'eg02m@S<!%7e0!sa$MQ<MO2g02m]S<NQ<M!&$S&!tB%!sY-g02n?S<!tJ&Q<MQ<JO4S<PO3!sJ+Q!sE0KO4S<QO3O2Q;k!u++Q!sX%!s4+!%f0%!tw%!tH'8Q;eQ:E!s='p!#pW&7!&;m$!sK%gQ;f!#N4$!s4%!#fI-!#gb,f6O2S<RO2S<S!#f^6!#My$T!$3c-1\Q<!']%%S<T!#f};!%:#'RQ!#aX'!%=o$>O2S<U!t<&S!t1&S!#Gn'2?!t''VQ;V!#a>+NO1O1S<Wf8f5!}G&!#O=2!$,'[!#NaI0!#Na+<X!#4Y'<X!#3^HQ!#Hh+!#Nj$f1O!#Ni0!$&t$!~^5f0Q1Xf6f5!#ep&O2!#ie,;PQ7uQ!%/t,C!%/t$;{!#9}%]O1Q:;!s@%!#bj'!$>Q-SO2f1fLfxp!'-9&!s=$;!%/s&!}2%!%/h5;A!%/J+<YQ!%/7+Q!#F&2;zQ;|Q;~Q<0Q!#DA2MQ8OQ8PQ8R!#DM+c!#DM9d!#DM7d!#DM+<4!#DM6d!#DM?!#BP&S<Z!#=>%!%yt$!#@1+_!#Bz3!#A&,<5!#@g%5!#D89f!#D8<g!#D8>g!#D8<h!u%+[!s8,!#D87!sP,\eQ<\Q8S!#C?+!vz'<7!vs0!#Bm%O2Q<8!vl1!#C/'!ve1!#Bd%S<]!v^&]!v^4!#C/'!vW/!%8w%<;!#D@4:!vP5!#B\%!#D02=!vB6!#8T,\O3S<!%|0%<^!#D,2!s?%S<_eQ<_!#D,>]O3S<!%zd$S<a!u]&a!vF'!#D,620!w@+b!sV&b!sV&S<c!#D0+5Q!$yx,98Q99Q!$yTR!$u6@lQ1@f7O2S<d!$t|-S<e!$u#+!s+$9Kf9!$t=,!$u/,!$u+4!s{$8O2S<f!$tr-S<g!$tu+!s{%Nf:!s{-!$t}1S<h!$u$X!$r-K!$t&@9!'m^$3S<iQ!$sl~!$slN2!td-jQ!$sf/!#GF+!$fec!s+$!'gK$s!s+$t!s+$u!s+$v!s+$!$f2%!s+$xQ!$`P0^!$`P7fO3S<k!}G&!$`P&!'UN'!$`M5!sB,VQ!s_'!$`J'8O1O1!s=$!sR,6p+030!t:%2!tW$!#:r%l!sD1n!$`J'ep!&>~&Vp!&9]&Xp!&59&h!}`$p+02V!$`J&!#EG,!#ES$!#GT$!#Gf<1!$8^&!#<B$!#qX&!tg&!'@|$!$_h+p!#GP~!#GP%3:!s+$!$^u%!s2$!$^l&;V!$^l4<WO2S<l!$^l+!#BK%mO6!$^i8<S!$8d%!#Db&<TO!%kp$2S<nQ;A!#8#%YQ<SO!$]o2!$+$%!sr$<nQ;OO!$94'O!tj%!s[-PQ1q!#`#%!tL+1[Q;MQ5VO2S<oQ27!+C7:!%mA$!s$2S<pO!$O>&;D!#nq$!#_&-<q!t]+<q!t]&o!t]$!%tm$!#bR&P!',l32KQ:=O2S<r!$]F2V!$Sp$[Q;_Q:`O2O3!$R2'!$Qz/!$\g,SO!$Q]&!$\d7Vp!#Xe$!$W&,Y!$U|-!$\a7Wp!#X`$!$VY,Z!s[0!$\^;Xp!#XP$!$V0,[f0O2S<s!sc&M!we0!uI+[p!$+e%<t!$-1-!$`l$<uQ!wS-<!$bK3I!sL%v!v3+W!wh%!$I:+<!$I:$Q<u!#>}%13=!s+$>!s+$?p!$\O4<x!wa0UQ<rO2Q:>O3S<y!$G84!tG%R!wT+S<z!$[~8NQ:V!y;%!$oH%!wb/X!w,/S<{!$[f8O!uw3!#T+%p!x_3!x&%!x_0S<|!$[]=P!t$3H!t$,!y+0!xJ%!y+/MS<}!$[TF\!x~%~!$[T1!$[Q:]f!$[Q1!+%k%!sE'!tU'!$[Q,!wc&]!#TX/S!$a+-]!ue&S!ue3K!y`$=0O2O!$[K1!zu9^p!$/g$S=1!zu/!$aA$=2!zu/=1!t;3L!vz%!$[\+=!$GF+=!$GF$Q=!#OQ&!$[Y8=4!w,5<s!$[Y2!vz5<~!$[V/WO1O1S=5!vu+\p!yN&!te$6!vx2\!vx0RO3S=7!v2,\!v{&R!uf3J!uf%O2S=8!$[P+Q8>!%FM$fTO3S=9!#m:,u!#mx'=:!#mx+!#i%'=;!#Gp&!s>'O!#mx,<[!#mx1=<!#mx8i!sv+=!#PT2j!#PT7!%DX&O2Q93!#Lf+S=>!#PW+!%D|'=?!#PZ8k!sG+!$Bk$Q=!%U^$!ui,A!#P]+!sS,B!#n+8l!sG+C!yY%=C!%N]0=D!#Pu+!sS,E!#Px5mO!#Px3S=F!#P{+!sF'S=G!sd,<?!sD&n!%NA,=H!#Po/!#i\'=IeS=JQ=IQ8SQ!#MB&=K!%N&8^O3S=L!wL0=L!wE'2V!s3,!tE,MQ8Y!s>'S=N!%N,>_O3S=!&Y&$S=P!wO&P!wO2QQ8_Q!sL+R!wH09!~?$TQ9p!w62SQ8d!%#O'=T!#QW0H!w$5UQ8g!s?'S=V!#Q];bO3S=W!sf%=W!sf,X!w2&!sB&S=YeS=ZQ=Y!#Qc>c!&K&%S=[!ur&!&Qr$O2S=\!#Qc86!x4+!#Tr%=!#Tr&S=^!#nmF!$fb5e!$fb%S=_!#o''9;Q4aQ!s7%!%H0,=`!$Gw7!#PV$m!'<$/=aO4S=b!#PEB!#n,D!%nY,!$ff\;RQ5DO3S=c!$]K+<B!$f?$=d!$I$&!soF=d!'#A';R!#bG'!#nsc<CQ<D!#;'1f2!#:s$<EO2S=e!'8D$=fQ1[Q<G!$MW$=g!#:Q+!'#I%=eO2!#6y0pB!#nbA;!#nb$afU!#NY%3p!$>K$fQp+01_O6S=!'1d%p!#MyA!#=<6m!{R%2S=i!#=<-O!zt%j!uN&k!#=?&i!#:W2!'rG&=l!uk&m!uk,m!uk&jO2!#Nr~!#Nr%!uV9]p!$K@%=n!uV/!'7`$=oQ<pO2S=p!uV'nQ=0O2S=q!$ia$=r!uD,r!#?\%oO!$b7<V!#Ia$=p+02<!$b7H!s'$:fxf8fvfrfq!$i^8P!'4c-<rQ<xQ<yQ<zQ<{Q<|Q!#E5+2Q!#A-:2!$i[/!#A-82Q=5O3Q!#@d5!#@T$=8!$iU+Q=9Q=:Q=;Q!#>|1==Q=>Q=?Q=AQ=BQ=DQ=EQ=FQ=GQ=HQ!#:|$=KQ=MQ=NQ=QQ=RQ=SQ=TQ=UQ=VQ=XQ!#7C'!#6h$!#6;B!#5O,!#5&~!#5&I!#4t2eO3S=s!#4tNs!#4t~!|3$!#4W'5dO2S=t!{L,t!#4WRQ!#4+O!#3P$=l!tG&u!tG,u!#33~!#33:!~W%=q!$m`$=v!t],v!~L~!~L:!$m]B<U!#MJ';L!$;//=!#T|+=!#T|&UO2S=xO2e!sg0!#\`$<V!#\V$Q!s_$!sL%!$\B%<lQ<mO6O:Q;8Q;ip!#Vy$!$C~+i3E3NEk!uN$Ef0O1i3F1s!u1$13F!u1%12k1112K!wU$FQ7Rg02n_S=y!u$$p!&<2'Q7QO4O6Q7SfkQ7RO1!$D^&!s+$DQ!&6G-WQ7@!&6G%1Q7{Q!%?#:!%;x$7>O2S=z!$q,&@!#O&${O2S=|!%>1-=zO!#_@2!%=i-=|Q!%=X&9z!sS/!%=M6!t=%7?O1S=}O2Q!%<~&9!t5++01nQ!%<c'!%<A$:4Q:6Q:7Q:8Q!%8|-!$]W$!u>%~Q!sw$!%8C&:@Q=~O!#ZJJ>0!${U91Q1?Q:PQ:QQ!%1;-!%0y$!tG$>1!tG&!%0`%:YQ>1O!#Sz>>2Q:[Q:^Q!%-A1!${AO!$#G9:f!$5DC!$O&-S>!s'$4!#7rB:l!#7:F:kQ!'Sh04|!%Uk%7>O2O3S>5!#7P,!%+yaf2Q;bO2S>6Q1qf4!w_&:q!'P$'1!wf&!&240!$|Y@>1!&$r$>8Q:!#@d&Up!%C;%>9p!%+R@!%+5$!tD%:!y+$S>;Q!%+8&:xQ>:O!%+,~!%+,0!%'u-!{F<2Q>2Q:zQ:{Q!%&g^!yXl}!yX+!yBm!y82~!y8%!y-M>8Q;0O2Q!xnA>;Q!%&C&;2!xX~!xX5!%&8CWQ={O2Q!%%t&;4Q7WO!%%i7O4O!#>|$@!&Q1+Jp+!&Tm%LO3S><!&N'-fi!s4-1O6Q26Q><p!$x7$fm!s/%1O6Q6JQ><!$YI%KQ25Q7]O1Q7ZO!&dp+>O4ei3G2PD!us$Gi3H2SL!s2$H!$TT$n2!uQ%000121!$TR,_i3I2H!s^%I!sR?212N!sX$ifaf1f5O!wJ$4!#=P&3!%af$~f0O1p!#AW%!w+'!s0%n2002!&ik$!w7$1!&ek+!&n$-71!&gG-!#A2$p!%#-$!u{&>!$~l/?!sM$O2S>!&>6&;O!%%b1:O1O1S>>!vP%5f^!&Q$+012QQ6z!tH$!+-U$!t`$7!sh$p!#Ci+i!sQ$c!s+$d!s+$!&ks$f!s+$!+1h$h!v=&Uf0fSfIfEfAf=f9f3O!z^$!$]/+6hO1g030X!&yj+UO3S>?!&tY/kO3S>@!%+p+HQ>?Q>@O3S>AQ2XQ>AO1S>B!sG/!su+VO3S>CQ6qO3S>D!sT$DO1S>EQ1q!$D9&!sU-W!$@R,!#bF$3S>FO3S>GO1S>HQ1DQ>G!{},!#]^&fWO3S>I!#^P$6!#R&+6!&/I%>IO!#Tl$>JO2f0Q>Gg0318!tP6XO3S>K!tS0nO3S>!|F$MO1S>N!tS$M!tS6!sb$!'<'%!&vs,6!&11$Q>!#Vj$>PO2S>QQ43Q>MQ>Pf!'+#&>OQ6sO3S>Rf4g031RS>S!t$%!zW-!'#G::!&y~+!#f]$!&u;&!zw$9Q1Zf!#n:21i!t^%!&zUJf2O!'CP%!&wG&RQ2Gp+01DO!&zR2=f!'dT%!#fu$EO1Q6kO!&zB+6mO2S>UQ1TQ6C!$'K'1!&X4$2Q6IQ1TQ3qp!+1,$!so,!',:/7O3S>VO2O2!tJ0!%SO&!}Q,B!'A\&!#Zo-0!ut%W!#|P,CQ6PQ73Q27!%`h&4O2O1O4!y?'=fdf:!$c8&!yM/eO3Q6!%k}'Q35Q6V!wG'fgf=O3i3J2E!#E#$Ji3K1E!s1$Ki3L3NEa!s3$L!#FT-i3M3LR!s?%Mi3N3Sa!sF%Ni3O3Sa1!s3$Oi3P3Sa0!s3$Pi3Q2C!sY%Qi3R3Hr!s3%Ri3S2Eg!s2$S!t,$!vx$o!ytC!$Je'f1f0O4S>X!z+&!,A:$6|!yz/<Q1Z!sW,2f1O4S>Y!z23l!w<%Z!z2J!sw,3f2O4S>[!zB+?!zB1GO2S>\!zE2!sf-4f3O4S>]!zU/H!yd-Q>]O3S>^O!'&#4!sk,5f4O4O3S>_!~<+!sK56f5!sK%!'9>%!{D+!&eM$!'&85!sb,7f6!sb%!'9+-!{q+L!{q/L!u3/!sg+8f7O4S>b!$O3%!t9%7C!{r,E!sR,9f8O4S>c!|&5!'C$%!|#+F!wW6:f9O4S>d!#|B-Fp!$v7$!#;G%B!ue$!|\+!#;N'A!v#%!|h1g!t%,;f:O4S>e!|x7h!$RE6f<f;O4!$\w$!}7%C!v:6=f<!sK&!#6WMK!'1W,j!ztB!'6k'L!'1G,d!#5s3M!'6k,eO1Q!'6^%!'6F$!'6-'g!#5b&D!xo%fi!xl'!s0$!'6'%!v]+7!u^,FfE!u^$!vZ'6N!vP6GfF!vP06R!vP6HfG!sK-=f:!sA,IfHO4S>f!#do$3J!#4}$!#4v+2c!s+$!+4;$e!s+$f!s+$g!s+$h!s+$ifj!wOCQ!#3{'N!wP-m!#3FJ>Y!#37'O!w[-g!w[4PQ>[!w\+h!~w0[!|[$!~t'>!+GG&[Q>_!~@-fj!~=3!~_'!'5?,l!x2+lO1Q>a!x20Q>bQ>f!{[6Q>c!{\8JfI!x20!u%,d!$Zy/!sV'KfJ!sV%g0322S>g!{o+O2S>hQ>e!sR,Lf:O4!s5/KO4S>iQ72!t/$h!#yj%>jQ>hQ>jf0f;O1i3T2f0pB013T!~,-O3S>k!sr-O3S>lQ>gQ>jQ>k!s%$l!t#$HQ>j!t#'m!sD$mf0f<!#I0$!sy-O2S>nQ>nQ3xQ>mQ>nO2O6!sh+Q>nf;fLf1O6O6!s>&@!tu$lf:fKf0!s<$!w9&eQ>iO3!#OL$J!s+$K!s+$L!#H7Li3U2z!ul%!#[f$!&\}%i3V1p!#ah%V01012112K12Pfhf^fZfVfRfNfHf2!sU$:!tQ9!#PP'B013M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#^N$!'sM$!sD$2K!#Me'!tX4p!'Mf&^f|fxftfpflf]f\f[f4!s\$=!wB&JQ2XQ>RO1S>oeQ>o!&RN-fYO3S>!&QN&!$'G2fZO3S>qQ!$'D->q!#~n%!|5$!s3'!$$W&Q8Y!s;'!$'>0WO2Q1WQ2!$$m$!#UP&Q8_!,5I&!$/?0d!}_%!,1]$!sU-d!,29'!$rb6f]O3S>r!}q,!s]'gQ!s<'!$&v+gQ2f!sH,W!,0B'1@Q2l!t#$S!#?R-!v?1N!#F],!$2}1!+fU&O!&[6,!s:,!vG/!sB1!$3-8J!$'6&>!&Ud%>!&Ud4!sP1!$3$8K!sn+!#pW%>t!$\t9!sP'!$2z5!+g//!vz,!sC2!$\t4!+fv'!s5+!w?0!sJ1!s_/N!u++u!wX'!xY&p!'Jy&!zw8p!%X5%>v!zz1v!w`-!s3+!zz0v!wR9!s~-?O3S>!&Wb%>x!w[&x!w[4!sI&!${<>@O3S>y!sp&z!w]&z!w]4!sI&!${<;AO3S>{!w_7!s<'!$3S:BO3S>|!sJ%>|!wZ/!s<&S>}!s]6CO3S>!&Y^%?0Q1@f5Q8|O!+iz$!%8n%!v,%f=!s?,TQ1Uf8O2S?1Q1Wf8!sI'E!sI2!$;V$f!$;U&Q8!#Dv3qO3S?2Q:5!#<+&g032PS?3Q?2O1S?4Q?3Q:5O1S?5O3S?6Q88!sa%!sp%O1Q?!s`&O1!s?$HQ!&nm'?3f1!sG$f!&nm+H!&nm&32n!&nm&pB!%3d,?7Q?2Q?4!%1W%?4O2Q:5Q?5!s7'5O2O<fIO4Q?6!%3o2N!%3o$?8!s902O3S?9O!%3o3NO!%3o%?:!s>45dO3S?;O2S?<Q87Q?8Q?9Q?:Q?;!%2yEN!sp-!%3o-NO1O2S?=!%3oP!st/?=!%3o33O4Q?<!$n]/g033OS?>!xW,tO3S??O!%41&?3Q?!'Bs$!sK-p!%4+%?@!sN0@!$D<$!$'y+f1Q96O1!$&v2!s%%!$9j+!&[z$G!&]m3!',Y,7f!&[V'!sX,F!sa4!'-3-aO!&^G4a!&^4$?A!$;B$?!'gP$!tXE!'/&'f!s~/!tX?b!ta-]!sX+!t?'!%+8B!s+$=af6!s1&7h!$es0!$gC14p!sE/!sQ2!%}1,!$fM~!%,-'!$dg74AO2O3Q9a!$fE~!$fE0!&W,-<jQ9W!tIN!%-aV!t>%!$z#+6!uVD!$j9?W!&U>/!sraa!&V20?C!$B;e4|Q57O3S?D!'64/!saG50!sa&E!%Md/!&RW&!$j\bQ!#3r4!&P8'2!#@&'f6O2S?Ff!$P\,!sM2?F!,oT$!sC&!s@&f3!%24,!s;&6Q1UO3S?GQ?!#k4+f!,B?$!+'-$!s7$6!s7%5O!$5Y4!%3$I!s+$!&Ne%f0f=fKfJf<!#>g/!%,|-fzO3S?HfBfPfQf^!#Cd$!$hG$^i3W7__sat1!#rf$Wi3X!s7&!$5X$X!s='Y5cstr!$63$Yi3Z!s5$!$6&$Z!sr$!$i;%i3[2E!s>%[!#sa&!&J~$\3H1!sf%\i3]2!sr&]i3^2q!s2%^i3_3H1!#w0$_i3`3H1!$7A$`i3a3H1!$7T$a!sk%!s+$1i3b2!tV&b!tV$!sD%!$7~?2N!s+$`!s8$!$82AO4!#?X$3Kf0O1Q>Hg0342Q>NQ>Qf0O3i3c2NE!sH$c!#z3'!$4[:1qQ>BQ1DQ>A!#oq5!yT$!#qF%!x;-1kO3S?J!yW'Q?!,AV%?!#qV%O2g034!'iJ$!#vw%4p+0!s0%6!#vw'5!#vw/!s'$4O2S?!+0[%2!+jf$?!+0[-!--X$S?MO3fVfUfW!|W$!%~O$!%|k%!%S#$fX!%vG$?N!tB%2S?!'6l$!%2[%8!s=&!%y4'8Q?N!%|s61E!%4H$7!#q8+Y!}c$\Q;6O2O2S?PO2S?Q!w[&BQ!%U4$?OQ!%Tm'1Zp!&KW$!#jc0f!se%RO2S?S!%U7/?!&K4$!%Tp,1q!xO%Q!%8Z6fYO3S?T!#uE/oO3S?U!%8:$1[Q>pQ:oO2Q1[Q6!$jS21g!tW%!,Ae%!tE$f!#]f'HQ?TQ?!xx$WO1!%VI%!%8,$!tZ'f0!%;Q&PQ7w!t4&xQ>T!s~%X!%V+03x!sh%O2!u:0ZO3S?Y!#CR/0O3S?ZO2S?[g036O!t?&?[!%VX/HQ2!#x8/!#Gh$\O3!-JK&!u@-YQ?!t6$]O!%Vl&<LQ2KQ?\O2S?^!%VQ/36j!sW&2f0O4!$=C%!|a$Q1DQ?W!|?,!#Y+&6!#SW%6uQ>!+3z%!sQ$]!sQ-!#X`%6!$@R+!'pX%S?_Q>q!sZ%!xS'?^Q!v]+!#yX%HQ2b!ue02O3S?`O!$=1,!#X/&!#6~-3O3S?a!}i,!#nX%>r!t?$3rQ!#Ml,!}@%3S?b!s6$!z0,f0!sJ05O3S?c!yz+2j!yo/!,xZ&S?dQ1!%A\0!s^$e!zD3m!sT%fO2S?gO2S?h!yN/KQ!%][3!z8%!sM1bQ;qQ;rf0Q?dQ?g!#P@,hQ?c!#e9'?3Q2hO1S?iQ?3Q?cO1S?jO3S?k!#P-??7!sn$i!#O1&iO2Q?cQ?j!s7'jO2O<f2O4Q?k!#OB2<!#OB%l!s90!x+$m!#OB4<O!#OB&n!s>4!#OB$oO2S?pQ87Q?lQ?mQ?nQ?o!#NLE<!sp-!#OB-!'tF$?q!#OBP!st/?q!#OB21aO4Q?p!#OB%=O!%\00!,R[$?r!#O&-fbO3S?s!#O#/s!#OO69O3S?t!sN0t!#OO$>!#]93!tB%!s;'O!$m1,>u!#A&0!%]c2;O3Q2Qp!,<p$!%]`;<!#\l%!#ZI+!$mt-!sx,fhO3S?u!$oH%!su03C!sh2S!s9'!#]i+3!'pL$!#]Y&!,Y,%O2Q3F!#]Q0!,Yl&!#]Q-3L!#]6$3L!t72_!,Wa&!#]6:flO3S?!#^L$S?!#4f%?w!#]33?!'7l28WQ!,V:&!#\{0!s<'!sP+3SQ3R!sH,kQ8lQ!,VC&?xeQ?xQ8S!'G7$!v//8@!v/08!#[o+A!v/1!s@&!#`Z>GO3S?!#_h%?z!vJ%?z!vJ4!sI&!vJ3<!#A\$S?{!v=&{!v=4!sI&!v=0;l!v=7!s<'!#`::JO3S?!#`:%?|!vU2!s?&S?}eQ?}Q8TQ8XQ8ZQ8^Q8`Q8cQ8eQ8fQ8hQ8jQ!'@C%}Q<3!$lR/8q!uw%8!#lC&fB!';6$?~!v_8f}O3S@!#`y$S@1!sc%@!#i_&f3!':H%H!':H/@2Q99fI!':<$@3!#Z,5!%\s2!,&~&7bO3!#Z++<@O!'`6+!#Y&0!'8q-!tj%4!$mz%!s?$@4!%]c%!t264!t2-!s:'9FO3Q4g!t=+!#Y&@!,'Y,!%^A%3Q4p!'5hF!&VG<>!#S{E!#SCV!#S5%1!#S5G!,&<%!#S#+!#U]_!''r$9R!#VQI!+q},!%`@b51Q5E!#Yu+6!#U<`Q!z{2;c!#Sz+!{p%!$;T$TQ5R!%T6&W!'^J&@5Q1DQ7vQ1Wf6!%|@'!{w%[f4Q;hO2!#TZ$!#BA-7O2O2S@6!#][$!%`a8!#TkI!$q7&1j!$q7$PQ<7f[Q4DfZ!+@A$Np+02HO!#QA$!$d+$!$b;$!$bG$!$d+/!s+$a!%`s/!#30'{O3S@7!u=0TO!#GQ%[Q8oQ<vO!%`n$i3d3H!#U]%di3e3H!#UY%!$d]$_!s+$!#S9$!#T//!s+$!%@v~B213Y!s+$!#Vg/!s+$[!ul,?dQ?g!u@$O!%at=fQ@!+^1&O!#HM0@8Q>!-8D&!%_u$<LQ?bQ?bO2Q<NQ?b!$Ng$ef1O6i3f2PGpB013f!#Ut%!$MT01!$N$2!#Ur%!sD'!$Q#/!#Ps5!$'<'Q>KQ1[Q>OQ;TO2O4S@9!$-U6Q>LQ!$Fu$?R!sM%:!%bZ3!s`%!s4+:!%bZ8?NQ?S!%bZ-6p+01]!%bZ0?O!%bZ11E!#Ui'!&,M$7!#Tr%!++e%!#UQ+:Q1ZfZQ;!&w_$@;!#U[1@;!#Qq-1>Q?QO2!#TT$!s}$!$gU-Q7=!#X?%6p!+6{%28O3Q?NO2Q!$g7$8!sD,Q?NO4O6i3g3Hk!$,P$gi3h2!s2&hg037K!sU/LQ?MfVfUp+01SfT!#G}%2!#G}12O!'v[J!'vP'!'L'+bO3S@!'OA'eQ!'u]B!'u3D!'t^D!'r^D!'r1D!'tj,!'o@b!s+$!%Qc$nS@=!'o0<EQ!,K9$[f4Q<FO2O3Q@5Q?1Q!'n'g@>!%e5&1f!%e5$6s!#7J%@O!%d{&8p!+F+%@?!sO%!xq%4!sG026O2S@@f1f[fcfsfwp+01^!%eAC!#`%'!sy$5!$CV'!%?H$@!%e_,@B!%e_-!#RV$>EQ1DQ>D!#b55VO3S@!#LK%!#b5-lO3S@D!#No%[Q@!#L4%@C!}O%EO2S@FO2Q!$V3+@Q?3Q>CO1S@GQ?3Q6qO1S@HO3S@IO1S@JQ1DQ@IQ!sb%KO2S@LQ87Q>EQ@FQ@JQ@Kg039PQ>!sM$!#URA>CQ@G!#S:%@GO2Q6qQ@H!s7'HO2O<S@MO3g03:9!sy$E!tK%Q@Mg03:bS@NQ@EO1O6O6f0O4Q@L!#U|23!#U|$@O!s902O3S@PO!#U|33O!#U|%@Q!s>45dO3S@RO2S@SQ87Q@OQ@PQ@QQ@R!#U-E3!sp-!#U|-!xk&T!#U|P!st/@T!#U|3XO4Q@S!#4}%4!#4}14!#UT&?T!#UD/T!s>+Z!s>0Z!#U\0C!#U\6C!#U\0!$3''!,yW&S@U!#Un@2O3Q2Qfw!#Tt1!#_=%!#U^8!%n3-!#Uj,aO3S@VQ2QfM!st0t!#Ub-!-<7&!$4M+z!#RY/!-9:%O2Q2|!$8h1!#S;&!#RY8f!y<$!%>$%@X!#Nx%X!u=2_Q!sI&!#RV234!s`&Y!w$%@Y!#RV3!sI&!#Um0!-7L,!sP'g!s<+!#Um+>Q!%|i$1!#Um,!-5b%@ZeQ@ZQ8S!$6g+!v:'>!&3+0!$6`&@[O2Q>!&3/1!$6Z'!v=-!$6?$WQ>!#UU4>!#UU8!$5t%S@\!u}&\!$6y4!$6?2>}!$6a2|!sH2?0Q>~!uu2!$6'&@]eQ@]!$??+V!$;y'!$??0W!$??7W!sT&!$??-!s:,!yU0!sB0!$??8!'yR&S@^!yV&^!vW4!sP1!$??8Y!sn+!$YO%@_!$??9!sP'!$??5!'zZ&!$??7Z!s^4!tK+[!sA'!s5+!w@2!sM1S@`eQ@`!%G93!sK$\!sK+!%qm%@!%qm:;!yO'!%qf%@!%qf&Q!#Y`:v!#bJ%S@c!sY&!$FD$!#Y]&@2Q95Q@3Q8Nf6!#Yn%M!#Yn-Q99fN!$4o&!'l~R!$2{,!#DS&!'lc'!'lX'!'lM'!+<`+eQ!'l4:!'kq'!'k['!'kM'!sn+!'m2+!'k_'FO3S@d!s=&@<Q!'j~:@e!u/&@e!%It/@f!$4Q7!%tO,!'jF$!s1%K!%tt-!%tJ/!%t',!'ip$!s1%N!sW3!$4T~zQ!%r=@3iQ9!+xK$3!%r:9!tay!%u^=12!ta-!%u[N!'g:D!'ecD!'d?D!'cTD!'c#D!'bRD!'h_,!'^S3@gO!%vl~!%vl5!%~;N!$3W&5Q!']8$9O2S@h!#6/'!sF+7Q!s</!']2&3!#]`$;h!xm$1Df@Q1Tf=!'\}09f;!/%G&!s[$!-Li&W!/&0&9kQ!'[u~!'[uS@i!%zK-L!%zK+Np!&0_/W!+%_'!%z;+<5Q8u!$m9+fO1O1!sM$!sb+=1!s|$!#G:%ZO!#OF&!&mn&f?fEfVp+01Bp!-::&Ep+01Fp+01Jp!'[D/!&bx%!%ys,!#]l$!%yy%!#`Z$!#`lB!#Nc$;A!%y^2d!s+$!#`2~!#`2J;i3i!'Z1$!sf%i!s+$!#`H5i3j3PG!tK%j!uO&?L!%zS4?MO2S@j!%zS+!$3U$@k!%zS:!#SF%fWO2S@!#r4%@!%zH%@BQ@l!#@k$!'Y902NfNO1Q@CO2S@!$>5$!#gn&0!si11[Q@A!tu$f0!sp+!-&t-!$5p'1lO2S@!$3I3!#;j%oO2!t5/!tS&OO1Q>IO2S@!+3K%@q!'$]-!#Op%!%&E+@!%UI%@p!tZ8Nf}O1Q@DO2S@s!t=,!s{$Q!-+?2p+01e!tk%t!#Vw2!%Lt+@u!t@6!#Vz$@F!t-2!tR&~O1!%+I$!s~5!%L=+@v!s~/f0!$;k$;@S@wp+028!#cb%@@!#QY-S@x!$u;5!'^z%O1S@yQ>KfPp+01UfZfLf0O!%F?,@xQ@yO2Q3qfPO!%94%3hQ@x!#5i$!w`/!xC$9!yo$!u9+!+#v$@z!tP64!$ve'!t+$Q!t+'!v-%QO1Q6vO2Q@z!t63!-?+$>qO2S@!$[Z&!vh,p!-FC$!$47%!x$1hO!#i+$!tj%6!tj%!'_V+@!'_V$Q@{!v}&!uR2!#ex&!sf1}!uR65!uR1!%{z$!&qn$!sq%;p!+u-%@~!z1$!t7&!{'+!-a/$A0!t&67!x$+A!t,&TO!#Gk&P!zl%!t2-1O2Q>TO2SA2f^O6!uI,A!u='7!t9%3!t966!u=1S!u=4<!v5$!}\%!$|z$=!$/3/3O3SA4!uO/9!sj$!t9+6p!u@%5!&sq'^!u7,!t+$2!x55j!x5%SA6f_O6SA7!tJ&<Q?`!uQ$6!vd/QA1O4SA8!u/0=!tl%2SA9!wF/!tx%>Z!xR+:!v;%:!v;69!wN,;!v>%V!wN-!%%A,EO1Q?aO2SA<f|!wI/1[QA<!uS3k!zb0!-dW$A=QA5!t2%U!wJ4>p!$E7$!wJ,?Q?c!uC+?f!ss+;!wB1>>!%$s$!u$5FO1Q@8O2SA>f}O6SA!+fX&>Q?b!u0'>!vF4QA;O4SA@!tm0?p!#e{%1!&[=%Q6~!#6U7n!xB%A!$bX'Pfb!ta,GO1Q?eO2SABf~O6SAC!#WU&=!t\$B!u_$O3SADQ81!w&01!%/w6p!$I%$O2QAAO2SAE!u?&!$8|$A!-=$$SAGQ!-9w$!#3&'AF!#?>$!s='SAHQ88Q!#EY%TQ1@!$yX$2R!s4%Q1@Q@NQ1T!$e'%!%C+$!$e'&AIQAG!vo'E!sc/!t\,!t3$J!sB/5HO1SAKO2g03=BSALQ1!#G44[!tY0!s19[!sS&3x!$h0$=h!s7%g03>KQ1[!u&&4!{<%3B!s^$KSAMQAFQAJ!#eW%AJO!#~R&!s=$O3eQ48QAKg03>o!#eY&!s%$2!-E#$!t\9?!#fO'!#l,$!s>'vQ5!#iC&5!#iC$ANOB!wH&!s,+!sF$!w\'!$@;%AH!$=8,?r!#Je;!$1F2fQ?AO3SAO!#sd1SAP!#TL1!+j+$!$b&3<d!+@G/!&Iu,!%wf-!#T&E!$[_E!s+451Q5=O3SAQ!s7'!'^\-9!#W-%7lO3SARQ5IO3SASQ4}Q9S!$^=g!sr$!+ek'!#PY+!$1u8!'_w99O6SAT!t8AA!t81!%j{X!s+$!#QQ4n!#Q&<!#3a/f2f3O2SAUQ7w!$\[$SAV!zf$!$\x%f7Q5!#p0$f9!sb,5Xf7O2SAW!#3T$A!#b+,!#OqWn!#@</Nf[O1!-~1$!#AU6K!#5^19O3SAX!#<V321!#:%/!+v&$2Q3q!t+%!s;'!sP$QAX!t'/z!tR&f2fAO!#O%$^!#LG+2~!#CW2!-II-f`O!vp$Y!u2%AF!#6z$AGQAY!#8q$Ze!sl$SpB213@p!#N5'!s2,!%vx+!#D~&RO1Q6oO2Q@}!#<-'!#BZ'49QA0!#Ay,!#Ab/!,C=&SQ2TfSO1O1SA[O2QA3O2QA7Q!#?@'!#?1-2NfV!s[+!%km&A:!#>],!#>K+42QA=O2QA?QA@QACQAD!#4e%<!#sy1<O!$%x;1@Q!#4K?p!&VJ+!$=K%7Q<d!#a8I!$hmG!#`b%kO2SA\O3SA]Q4}QAR!#3Zf!$i1$A\!#3ZI!u#F7s!$j3$A^!tt1AT!#3M~!#3M2f0f6O2QAV!#?F&f!}h%!+rs$!|2'A!+[%$QAWO2f9!#3-l!~r/J!~r28O3SA_O2Q>W!~`+!,-<$!%i4%Q!-Nn&!$Y`$4Q!sK,p+020QA!%1+/r!sV&f4fJ!~p1Q!~-N!%b#8!sL$!%8s$!$]]$>JQ!%Wl$>P!#3p2QO1Q>pO2SA`!#5r7AO1!$^,$?V!#Q{1A!$\T+Aa!#P7$A`!#P7%!$^H'2RQ6x!sN+6!%/Z$Q2P!vB$6yQ!$]}$1HQ1!%Cc:f0!%CW%!%Q<$4!+kr$12KfPQ?`f1!,Nv'!%DG6?`!%Wi/3{!'Cu%!sT9A4!t90!sL+!t,+f0!%E#%VO2SAb!tX&Q!s='!#LK$2SAc!vX%!th0Ac!u2$!t{0!s['FO2SAd!t7/!-iC&XO2SAe!$a'-!w}%YO1Q@!tT$f!w}8I!z}2!~9$g!#:q31o!#:q/!$ZG$Ah!xG,h!xG&f!#<~+f!,oc/AdQAb!uM1>\!u3&WO2SAiO3Q!,Pm$!sC$2G!uu,;!wA$G!,Pm%1I!,Pm1N0!#G1$k!vG,HO2QAe!,Ph&!s:&fX!tN%!s5%IfY!$dr&!s7%JfZ!&3%$2Gf[!tN$!vi1\O1Q@!ty$j!vi4f0!vf2:!-CV522!vc0@!vc%k!vc,k!vc&jO!#^<&NQ6y!tm&KQ!-o'5p!-lP&MO!%K~0E!/<U,1O1Q!/<H&TQ!/;w'2!#=%$lO!$lI&!/$[$3O!/&a'Am!sW$q!0-@$!sr$4O1Q?uO!#]Z3!,rs$3CO2SAn!v=55O1Q>!#\G42!$Kw$Ao!v3+E!v3%p!v3,p!v3&n!yp&12ci3k3NK!'hX$k!s9$!%PX$!%PR%i3l3r!,_V$3l!vQ8KO2SAqQAq!vT2Dfd!vT'!vx%!x`%O!-}O&!$-y&!#lG'!/#;'!v_,p!%?B&!//l%!%ZD&OO!#V#,OO1Q3<!ve+!$8$&D!-hy02D!-hy%!w00p!-#&$!w3&r!~58Q!w6'!vy5!%hP+As!vy&r!vy$+01i!tI,E!&b:4@!x+38!x+%tO2SAu!&bO2K!&Zk$[Q7!+:,39!s^%v!vx$!#Xo$LQ!,?Q/!&bd,!//f$27Q7[O1!&bi9Kp+02N!&^,/Nf!&biB!,EZ&f!&]e+Of!&biGMp!%$O$!$w;$!+@='!wn6!#Hn/p!#Hn$w!wx8XO1Q8@O2Q:3!uq+L!wx%!#;^+Ax!wx&w!{s'!&-~CAy!w\0JQAu!w]&EQAt!#[@$z!wK&!$v50AO!%`Q,K!xr&AQ!w}$!tp'GO!#^X/!#`r'F!#d/'4SA{!&c48CQ9w!&a5$!,L+&!x,-M!wP/SA|!&c48DQ9{!si%!xp0!+LE%!si1}!&bz7:!#w,$p!xy-!&]=$!xy/MSA~!&2U/!&b^9!-jL$B0!&b^IRf!&b^1!#3T$!&^g&R!tU'1!tW,!wo&RQ<M!wb,R!'6I$!&b2'!wU5M!wU,!zc6[!zc/s!zc$B1!zc8[O1Q;lO2Q:H!t?%!#px$B!#}|'QB2!z`%B1!z`+!&5?6B3!vb5;9!&b;DB0!&b;/!'~d$B4!vR+Q!xg'!te$5!vU2QQ!+M:/!y[&GQ!#4M1!'7d%O2SB6!&b'$!vp+;<O2O1SB7O4!%J[5rO3SB8Q<!#<{+?3QB8O1SB9Q?3Q<MO1SB:O3SB;!$JzBB8QB9!#`+%B9O2Q<MQB:!s7':O2O<fGO4SB<QB;!$v//sO3SB=O1SB>!w[$U!tT$!#C9$B?!$v52JO3SB@O1SBA!sT-!#@&$BB!$G]+!,3}'BC!sN&!s>+O2Q8?Q8]!#Mu-SBDQ8>Q;}!$v+%RO3SBE!$v/;M!$v/1SBF!$v2;y!$H9$eO3SBG!$H<0H!sk2HQ8S!s<'SBI!$AB+@!'340@!'34'2V!s3,!$-g&SBJQ8Y!s>'SBK!$Gb;|O3SB!&aT%BMO2Q1WQBM!tc2NQ8_Q!sL+O!$A1/!$p9$TQ@1!$@w/SBPQ8dQ!$p_&BQ!%]98~O3SB!-:G,!sc'SQ8gQ!s?&SBT!$sN:1@O3SB!#S:%B!sf-V!$A$%!sB&SBWeSBXQBWQ8S!,0:'BY!$w-,~!v}0!'7S%O2Q90!vu/ZQ8Y!sC'SB[!vu0!'Sq$WQ<8!v]2\Q8_!'7k&SB]!'740]!v]%<]!v]2^Q8d!'81'B_!v]0!'7N&!vP/`Q8g!'S_'Ba!sV,<>Q<=!sN,b!'7'&!'S\%BceSBdQBc!$HW+!&hj'Be!$HZ2oO!$HZ6oO!$HZ4!s:,!tJ,f!$H]+!sE'SBgQ8[Q<!'jC%SBh!$H9'!'7q+Bi!$H<721!sG+j!vd%Bj!vd2k!$H?'!sS-l!v;,9o!vc0m!$H6'!+ix+Bn!$H9423O!$H9-23!&lW,Bo!$H<-!sP+SBpeSBqQBp!$H?72!/fp&SBr!}<&!#GN$O2SBsQ92Q=\!$Gw:p!-^H$!se&t!se&t!se+u!$G}+9Q!$zD7!s%+!$GH2?!$F43@!$yJ'!,2?/b!$G=>E!$G4;!%TN'@<!$zV,]!$G/7!tk3!tb,?O3SBv!$H83!$gA'e!%Vr7!tn,!$Il&!sj5!$Hn'7b!tn-e!tn:!$Hk,Bw!%V>=4p!,3H/!%V10<f!,3q/8Q7h!'>I6!#t'&!sR1!#t'9SBx!%V`~!#t8$!%U&/!%VM-SBy!$Hu~1!%X-0!,4;'5cO2SBz!tW0{!$FOCZ!#i%Z!%#`O!'R4-B|!#jO_Bz!%VB0B}!su`!%$Z$!'|7+B~!suC!%W[,!sH:!%%#-!v~V!#l#$!#{J5|!+=H$5EO3SC0!&sE$C!wMI!sh%C1!&Na'!#yR1O8!$q8k!$L/%Q!#6r:!$K1'3!#<I'f8O2SC2!%X4-SC3!sP2C2!0D>$!sF'!#M?&5R!0DD$T!$r5$2!%'=%O2SC5!sf&8Q1UO3SC6Q!'dk&f9!s9&7!#9Y'!-W:$Wf9!/%,&C8!#NI-f7!tt%!#@1%C:!#N9'f7!-Wu&!%%V'!/s_&C!+<Q$SC!,&i'QC<!#m~$C9O!#{_4!$Lpmf0Q!%s11iO3SC!'R#&!sA01TO3SC!'m~$Q2VQ!s1&SC?!s4$!sZ%p+02aQC=!sD$Np!$64$fBfHfg!$tN$_p!-LG%2YO?SC@!#oq,!$K`C!#RQ22!-XN-p+01MO3SCAO2SC!-cM%C!+MM&!sY0=WO!#cI3!%&p%SC!+I-%CE!wS,E!wS&BO2!$L|~!$L|X!$L`-[!#Um5!/E@-frO3O2SC!-cz$SCG!v<2!sS$<IO2!'hk$CH!&xN$CI!v&,I!#Uo$CFO!&XM<K!#_F$!x{$1!&XMHHp+01ofmflfkfgff!&xN8E!&xN-AuQAyQAzQA{QA|QA}Q!#Z}+2Q!#WA:2!&xNAB0!sd$4O3Q!#Vw;B6!&xN$B7O4Q!#Th$B>QB?QBAQBBQBCQBDQBEQ!#R\1BGQBHQBIQBJQBKQBNQBOQBPQBQQBSQBTQBVQ!#NN$BYQBZQB[QB\QB]QB^QB_QB`QBaQBbQ!#K`$BeQBfQBgQBhQBiQBkQBlQBmQBnQBoQ!#G{'!#GN-!#FsN!#C2,!#A^D!#@ZD!#?KD!#>0D!#=[D!#=-~!#=-UC0!&{>$CJ!#<mNJ!#<m~!#<mIC3QC4QC5Q!#;T$C7Q!#;-'!#:r$C;!&zZ$CK!~y,K!#:R~!#:R+Q!#9'U!#8V$CD!u'&L!u',L!#8&~!#8&v!#7[$CH!&}C$CM!uA,M!#7A~!#7A8!$,g:!&AS&3!1's$!&AS$!&AM%f[f1f5fSfKfCfAO;p+01K!&ewX1!&ew&!$'?4AiO3QAZ!yy'012QQAb!&dp,!$$]$iO!&dp0h!s+'!%Agh!#<|&@!-^-$!#<Z%@sQ@!#ww+!%o6$CN!x7,N!$Y>%m!x7$Q@nfuO6Q?KfYO6!#il%6fVO2fFO6Q@jQ@k!%0>$GfVfUfTO3O<O!z/%!u9%L!%rN/0!%rN4!uk$ci3m2_H!sX$!+lr$k!&DI,!uh%!uq2!s+$d!&l&B!xq%!sLHf!sLHg!sLHh!sLG3l!sL712R!sL$212k!v@$=!s+$!|/$!&k'%l!s+$jQ5ueQ43Q5vQ5wQ1=g03?TSC!%7M$;QCOO!&Qi&COQ1GQ1!16o&COO4Q!17$-COO4f1g03A>Q!/8D+C!#to%g03Bjp+01R!-k`%Pp!/8z&R!%v8&1Q!%v8-!$m-$P!y}'1N!#sA$!#sT'!$%'%3f2f1f3g03Dn!s\$!s6$nf0!/,qT3O!/'R&S!%KH$!/#y5S!&fy+f0!&fv,DQ2\Q1DQ6l!#N%&[Q6kQ1cQ16O1SC!u>$!/#r3kQ!s?$!$sH$DQ2]Q2`O2SC!#e9$!s$&!wo$!/,qU4!uE+T!uE<T!#Pd$!uE,m!uE1>U!uE-mQ!u=:m!u=-!u27g03FoSC!x?$T!xZ&!+sS/!'mk$!+sS'1!'gf$CS!x]/!+fw$CTO3!&ct$!/,F'!/0<$!//d$!wK&!//_0!u+:F!u+<!w#J7!w#+W!w#%!/+35W!$CQ$[!$4o&>!/$o'2m!ts'U!s<$!u%,>V!u%&!/++2!s?'!yF+nQ!0Si&!u/&!w&%X!w&&W!w&0Xp+01VO2SC!$Jn%!y-$2SCV!w,/S!|d&8f7!/+#26Q!/'W7Z!1'N$[Q!/'W2:O3SC!,Z:&Q2u!uf,CW!uf/CW!uf&!/']2!s?'!uf+vQ!0R3&!wo1!tY'[!-;7$[Q!/'d2;O3SC!/'d'2!#kr,C!/'j/CX!tY&!/'j2!s?'!tY+~Q3!w?5\!w?&[!w?0\!vD$!{C+X!#4w2W!w9&<f;!-{0,!/,}'7O1Q!/,p+38!u2,!uU+>O3SC!/\//CY!t~%!/'U3!s?'!u?'39Q!0OH&!vp'3?!t1,6!s|06!s|'!/'X3!s|3@Q!0Mv&!v;+`!v;&_!v;0`p+01^!v;+\!v;3[!v;&@f?!v;'!$=w$;O!$:;$!v,6BO3SC!/-\/CZ!u/&!/'X2!s?'!u/+GQ!0Lk&!sP%!/+S-6\!sl&!/'[3\!sl2MQ!0KD&!us&d!us&c!us0dp+01b!us+`!us3_!us&DfC!/-H,6!/^v/!ul+FO3SC[!tp&!#5D2!s?'!tp+TQ!0I~&!uV-`!sd&Z!uV3`!sd2YQ!0Hj$!uT&h!uT&g!uT0hp!&2+$!uT&d!#3t$\!uW/!-kF$3!&kQ$!$QR'6a!}<&SQ2T!1&M%!t_1!uk+JO3!ti2]Q!0H#$g03HoSC]fE!#c?$!sa$3q!0G<$!0Go$3g03Jcp!/+V'!u1,!s6$j!u1+h!u1%^!u/,g!#:+$_fLfK!$ZL$1hO!$ZL/!s[%Q@=Q!%X@,\!-GE31dO3Q2NfuO!%/a%!/,h$d!$@X$\!sr&jO1Q6bf1fQfYfifmp+01T!%X8K1!sV$k!uE+i!uE%`!%X8+Ca!%X841!#]L%1h!%Tj$Cb!s902O3SCcO!%Tj2!u}$4>O3SCd!s>45dO3SCeO2SCfQ87QCbQCcQCdQCe!%StD1h!sp-!%Tj,!wd'g!%TjO!st0Cg!%Tj3MO4QCf!xI&i!xI2!v_$!$3[$!x#%QO2!sG'!s8$O!%T42fw!sM&!#VX0!%T-11e!$2s$j!&&s<!/8&$!so-!+CH?!s^-jO!&aA2?!+Jd$!$'}&!&@=%O2Q2V!s3,!#nI&Q8Y!&@_'!$3>1!%]g%SChO2Q1WQCh!to2_!%^2'!$'x1!'40%SCi!v^%CiQ!%M/26!&hd28W!'3:'1!%Ly/!s<'!$'_-!/'I%Q6t!sP,kQ8l!s?'SCjeQCj!$/M+B!x<'!$/J1C!$/J7!%Y{&O!$/J,!s:,!vY/!sB1!%P~8!0VD&SCk!vg&k!vg4!sP1!$6s0U!vc%@UQ!%Pl8!0U}'!%Pl4F!{'+!%Pl5F!s^4!u%+GO!$/Y-1G!%Pl9!sM'SCleQCl!%Pl8!&mZ&SCm!uu&m!v{'!%Pl1Ag!sO&n!sO&!$TY$!+`[-!+CQe!%Ma,!+AQ~zQ!%LT1<i!%L<~!%L<?<j!%K|9!%I,~!%I,8Q!%EN07!%EN1Q!z7'@[!+@[5!sE,>x!$X4+QO1O1Q>w!sJ-7D!t'$!#7}$2EO1Q7F!+@;%lfnfofpftf|p!+T;&Ip+01o!+@+a70!%E12!+?i~!+?i@C^!%-g$Co!%D?/C_O2SCp!%D?'!#@}&q!%D?%!%A0&!~x$!#Bi&L!#wB$!sE%!#ao%f0Q1cQ9UO1SCsO2QC`O!#a\'`!$OH41h!$OH&SCtO2SCuf!%D/2!'`y62N!0bZ$!tX'M!tX%vQ!tB0CaQCv!st+!0Bd$!$Ld,LO!'H+0!+l<$Cw!$k}&J!t',SCx!s3$!#Uy:!$l2&1n!'0c,HO2SCyO!$l<&C!t;0cO3SCz!/8Q'!#Vw8Cz!s}&m!s}-GO2SC!$lV@!t7/d!#WZ'n!$lcBIO2SC|O!$lc1fuO2SC}fq!ty1C}QCyO!$l]4fvO2SC~!t-/!s@'KO2SD0!&1X,!#Vl0C~QC|!sx7wO2!s0&JO2SD1!$k7Gfy!$k4@fxO2QD0!$k1+fxfK!tL%2GfyfL!$k'+fzfM!$k$'NQ2G!u7$012N!$bE-1!&O\/!yg%2O2SD!s'$3!$bE25!$ZR$!$U'&5p!#I#%!sj2c!sj%!$i|$!#}k$6Q6q!s_,6!$bQ,!$Y='@j!$bQ;!&'Q&f!$]J+8!$[y,`!wc%!$_z7!u604QD3!u7/4p!#MW%D2!tz-5Q>!%O#,5!vH&kQ!uG$!u,'!$hY%!$[D30!$[D-!$_p51mQ@t!+J;%p!$rb$!uL-7!uL0!x'%Q!$nJ2!|F1>L!$uv%8!#dn,!uj-9!#8\$!#`m-6t!#ZF$TQ?_QAlO2QAmQ2vQ!1-'-6O!%+G&!%GF%SD5!0fU/D6Q!$nn$7O!$nn&7!%@M%O2!{v58O2SD7!s3&!'JY$9gi3n3Hrb!w|$n!s+$Mi3o3RBC!s3$oi3p4RBA!'MK$pi3q3RB0!s3$qi3r2N!'@:$r!s+$O!s+$Q!s+$Ri3s2rapB013s!vZ?F!/S`5Q!v;%!va$@?!uQ&RO1Q6s!vU'6uQA[O!$r%0TO!$nE+!0pT&!%FF$1!#Ed+fV!#FA-!w4,W!w4+!#_M$!0o`1!0Ux-!%3O%@8!w-9YO2SD8QD8O3fN!tl,Z!tl&g03LiQ9gf6!#SZ%D9i3t3HeqpB213t!vQ$n!s+$!':G$o!s+$p!s+$q!s+$r!s+$!':Y$!':S%f~f4fzfvfnfffbf^f]f[f8O!#{'$!#{132p+01YfWfVfUO9f{!'a,a!#8h4D1!&B0/012QQC|!#z42D1!#z403n!s+'013KQ2XQCwO1SD:eQD:Q@w!}s%CzQC`QCtQCxf!$zh%OfC!%VM,CuQ3qfG!x#'!#>7,!xN$!'Xm&C`!x-%!#>_&6c!%P>,d!%QE+H!xp+dQ6cO!$xX3!'YD/OO3O2SD;!#?9$!#YO'o!#<}$!#YO&k!xg%!$@V+D<!#{Q$D;O!%Ui-D<!#A25j!#56'!tm$!0zo$!%KR-!#3|$0!#=S$2SD!'dx%1l!tD%>!#CQ$D?Q3qfJ!vD-D>!%K:'!-82$D@!%K:=AIQD?!t@&D=Q!%Jr2!t<$!sk$AQAKO2Q!%J]^AMQD>QDA!#Zm%DA!~2+!s=$!%J$'Q!%I$&J!%I$$J!%I$-!uJ$O<f0O4QD@!#ZP%mO!#ZP0mO!%;A8!%I12]QAOO!/4KH!$Tj0!%Hr-!$Tv1!s2+!,1ZH!$5zEAQ!%HF$DBQ4}Q9W!%;jf!'$Q$!$OJ'!srC!&@M,!%HhP7O6SDC!tZA!uN%!$8M3!#Q6]!%<77!|+$A!0M$$!#{O$EQ1@f5f!xb$aQ1qf8!}5+f5f6!%:]+f3f4O2SDDO!$8::!$7zB!%HA2M!#3u-SO3SDEO2!#3u0!&Gi$!}3$!/JB%1oO!%G|'!sg$!s;'QDFQDE!s~&f2f7f=!&QZ/!%Go9!%=]-fP!#5J$G!tS%D>!#3W$D?QDG!#E]$He!#9=+Q1TQ3fQD<!,%H&1l!}92l!}9:!%EN3!&[h8!s605!&[x%!|\b!%E:%Q!|Ng!%S2%0!++?%C!1]x$!%EMu!t,%s!t,+!u4+DC!%ERc!|5<f0!|/$A!#bB%1[f2!uY$!06$$q!|Z,!yB$5U!%EZ$!{y`6!#@`&20O2SD!/2j%1nO1!%Dt0!'fi-fRO3SDJ!{y%g!sX,QDIQDJ!sT&f2f8!$8n$!#pJ'!{10!%DT@213!&]X+QCr!#Vc%!'^6%CoQCrO2O2eQCpQCq!$:O&1lfLO2f>O6fxfLfKfJO3O:i3u3LRb!s{$upB013mi3v3Sb!'VU$v!$9vBi3w3Sb!s3$3w!$8=Bi3x2Kb!sR$x!sREy2C!sR%y!$9=Gn!sxEz2r!sx%z!$9iBO7i3{2H!sT%{i3|2g!$?x$|!sr$bQ5ve!#K4%!#KH;f1Q2L!$9?&!$}/$mg03MHQ62Q62!#zO%R!#zO/Sp+01Q!#CT'OO!#|}1!0uG%f3!0c8%3OMg03Q9Q6!$_3%QC]f!0II$!#@T$3qf!sg$Nf2!#ye%RgQ61!t:$QCSQCTf4f3!#6-%!,U_1!$4s$!#y61D!#y64L!#y6$]O!#y6&V!s<%2SDK!sY%!su%RO1Q6Kf1f9fAfQfUf{!#y6L!&YP$!v7+!-PL$DL!#y6+DM!#y6=!+wF$SDN!s902O3SDOO!#y63PO!#y6%DP!s>45dO3SDQO2SDRQ87QDNQDOQDPQDQ!#x@EP!sp-!#y6-!$8|$DS!#y6P!st/DS!#y6/ftO4QDR!xF&Q!xF2!%zH$!#y3$!%,e&!sG'!s8$!#y34!/8V&!#y34CAQ2QfR!#x~=N!#x~YRO!'[A=1SO3SD!y;%!#ui&DT!#qe&2V!s3,!#u[-!s;&!#uT/C!,SW%C?!tt2_!$e7&!'Z~=1UO3SD!%'U%D!%XT%DV!#uV3!sI&!%,E7p!0E`$SDW!#V=+!#uX+!s<'!%,B:WO3SD!0<n%DX!#uS1!s?&SDYeQDY!#y[$f!+os&!#yX-f!+om4f!+oj,!xs%!s7,!#yO0!s?+!#yL4f!+o='D!,AF%D!,AF6!sM+!%&04f!+o1'D[!v}&[!#yU5!sM+!#yR1f!+oR5!#yO$!s@,!#yL0f!%,?&!s2&!#yF3!sG+SD\eQD\!#yC4f!%+v'D!+j`%D]!vi'!+k82!x9-_!%%d&D!&Nm%D!&Nm&!#yMz!#P]:9N!/3~=!/3_/!&H529K!#G<H!/-[C!#yLn!&Fb'A\!&FU;!#yW~!#yWF1_!#yW,fx!zZ+!#3-0gO3SD!'zu&!#yl0!sZ,2VQD!'{A/xO1O1!s:$!sL&6p!0;J%1g!$7M$_!#WL+!sD/o!,;@'TfVfWfXf\fdfhfp!#4$$!#y}`C\!#y}~!#y}QS!#]R%`!#y}0TO2SDa!#y}+!$O&$Db!&?>72wQDLO2SDcQ1TQDMQ!1ua&!#x@0f4!#ug/JO3O3SDd!#qr/KQ!#q-1!&k1$DeO2SDf!#qr11!,8b'D!s^4!-_D$Dg!#oj+1!-d'/1MO!%Pl+1!,9+,1!&5C$!#a\4R!#{h'Dh!#r28!#D/$!,9H/1Y!#r2U1UQDfO2!#D41KO2QDe!uF-!-bV/1L!uF/!-'W%1LQ!ux$2!#E`+!uQ/6M!uE%i!#r6:N!vt3FO2!xD$!tb'!,7H/1X!#rH21!'HQ/1NO3SD!+0$$!#}WCYO1O6QD7!#pb%}3Hr!%_V$}i3~3ridpB013~!sp=QDj!sq&X!#oo,!2HA$!#}HHO!#}H'Y!#}HB9O2SDk!#}H3`O2SDlf\!#}H0Dl!uN%1!#oN2aO2SDm!t-/!s@';O2SDn!#}H;DmQDk!sx7bO!#}H&:O2SDo!#}HHd!#}HAcO2QDn!#}H,cf;!#}H'df<!#}H,ef=!#}H'>!#}H2!s:'!x2=!wU/V!wU+`!#xd71ap+01WO!#xd-D!$T+%T!s:$!#9F,X!#H2&!#xy0!#xO9!s`/]!+?i,!wE'7QC{!wc'13}!s+$M!s+$o!s+$p!s+$qp!#x$9!{1$s!u}JU!u}+_!{>->!#x/,!v+%`!vR%!v+'?O1QD!%gq-!#Gb&3UO2Q3X!#x/+!+@l$1!#DG,C!#Dy-Q3^!vB&E!vB+E!vB2\!vB5!tu%FO2SDpQDpO3fEQ3bQD!'cB$!#wJ$}!s+$!#wJNff1fbf^fVfNfJfFfEfCf5O?ff!#v~to!#v~4Dk!#v~3o!#v~1!uI%}f8f3f6!-5W$!#y331Sfyf8f7f6!$uk%KQ2XQDdO1SDqeQDq!#wO%U!xv0KO3QDL!#:F5P!#:F+rf5f4fqf7f3!&OC0DLQDr!#i3$!&zl$D!#w,/6LQDi!sE%!/W&$1TQ31Q6L!sK+D!#Z[,W!zU%!#<-/SDsO2SDt!t>'!%lX%!$&c$O!#w8/sQDh!t:%!sA$!#vw+C!,Sl$SDu!}H&O!$9x'V!#vV'!&L3$Dv!#vVA!-o2&CU!#vV4!1]c&Dw!#vVgCVQDw!#vV&w!|Y+!s=$!#vV47!#vV$7!#vV-!uJ$!#vV&v!#Ws%U!#Ws1UO!#lC5!#l@4!s+$;Qf4!#l614Q4m!%KO%:d!#l;a!#s;$Bz!#l;f!%F~$!#uc4!#uAP6O6SD!u+H!'ul1!#LvW!#l&4!zd$5P!#u6$3!xr'f4!#u6$qf!&9Y&DD!sI%2O2!#kzM!#kt+2Nf:O!$&e&!2oX$!#De,[p+01YO2SDy!yK&WO!#tc'!s^$!s;'QDy!sr&f2f7O7!uk$!#t^9!#;Z&!tB$!&W:%QC!#[I&u!sF&!#HM$z!#tV-Dt!{1&T!{12T!{17!-aZ84o!#}bf7s!#qv/SD{!y~CD{QDxO7!y7p!&{J$!#r8%!v|$5PQDD!#r9$!xuP6T!#5f$!2;g&!vv&VO1Q6SQ3=!s?&f2!--K/oQ!wf0!#oS,!#q3C2N!&',$!xr$!&b0%QCS!xr&`!sF&O2O2eQDaQDbO6f_f4f3!+_#$O:i403LR'pB2140!#;^%!,+e$}i412!0Uq$4!#qC$~Q5we!&zS&!+rc%?!s+$@!2%7+Kp!&ml&MO!%#|&LQ25Q47O1Q5jO3!#Ss%!&9d%Mi425ATOPR!tR$!&RF$!#?[%!%,SF3q!sLHr!sLHN!#rHGO!sLHP!sLHQ!sLHR!sLHs!#s\Bi432SHpB0143i442GR!s2$4!#vcC452A!sR%5!sRE62GL!sR$6!sRE72C!}h$47!sRE82WF!sR$8!sR?2!sR$94Hoff!sT$!#EO$!%:_%i4:2Hv!s>$!+Rn$Si4;2Hk!s8$;!s~21!w+72q!sLH0!wR21!wR/!sL+1!sLH2!sLCi4<2M!wf%<i4=1!uW%!+w3$Li4>1!v$%!%4'$!#I/$Bi4?2st!s>$?o").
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
  ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#&x5p%1p%2p%3p%4p%5p%6p'2p'3g0000g001\S10g002?S11g002]S12Q!s%1g003BS13O1O1S14O1S15O1S16O1S17O1S18!sA%9g003gS1:Q10Q11Q!sM%;O1S1<O1pB1000S1=Q1=g00[:S1>g03TnO1g008XS1?f3f2O2g00>IS1@g00fYS1Af4O1Q!s5$hZS1Bf4f3O2!s7%jYS1Cf3!sF'l\S1D!sF/n]S1E!s7%g010_S1F!s4%!s$'g03VSS1Gf2!s>$3g03X:S1Hg02B>S1If5f4!s<$YaS1Jp,2rcf4O2Q1?f8f6O2!uK%!s+/f0Q1Af6!ta$Q1Bf7f6!t\$Q1C!s<+D!s<-E!s2'F!s/%!s$'!se&8f7!se+7!se+!s<,E!s2'F!s/%!sc'Gf6!s7$3Q1HQ1If9f8O3Q!u9'8!u9%<f:!u9;Bf:f9!tH+:!tH+;f:!tH+!s2&F!s/%!u,-Cf;!sW+<f;!sW+!s2&F!s/%!tw':!s5$!tw'=f<!tw-<!tw%@f>!tw;Cf=!t:+?f>!t:+!s2&F!s/%!ti+Df@f?!sK+!s2&F!s/%!t]%>!s3$!t]'Af@!t]-@!t]%DfB!t];DfBfA!t-+CfB!t-%!s/$!s=+DfC!s=%!s/&GfB!s1$!tC'EfD!tC-D!tC%HfF!tC;EfFfE!sx%GfF!sx%E!s1$!sx'HfG!sx-GO2fDQ1AfK!|H&3[PS1KfL!|W'@DS1Lg014aS1Mg00>dS1NQ1:Q1M!}d$?>S1OQ1LQ!sD$?RS1PQ1Lg00@bS1Qg00B5S1RQ1MO4S1Sg00C1S1T!sW$QQ!s?+Uf1g016jS1VfNO1O6g00E5S1WQ1Mf0O2S1XO3!t_%FQS1Yg00F3S1Zg018WS1[f1O1O2S1\!vu$Ng008:S1]g01>6S1^Q!sH%g00NoS1_Q!#5/3Q!#4g&`O1!s$'S1aO2Q1ZO3S1b!tJ%EWS1cQ!tE$<MS1d!tE%!tB$cg00J?S1e!t:+1:^S1fQ!sL&1S1gO2g01CoS1h!wC$!u%%i!t~$1abS1jg03]NS1kg03_=S1l!sr&Q1gO3g01bBS1mO!#4b'S1n!xg%i201rpB1120i213rid!s3$!{r%LQ1M!s+'!x#+Q!wz'Q1SQ1Uf3Q1VfPO1O6Q!w:%!t,$oO3!sZ>2Q1VfQ!sZ-!uE$p!tx$>VS1q!sb$Lf5f3O3!wC$]DQ1cQ!vA%5O1Q!v<%5!v<%rO2S1sg01IoS1tf3!vx%!sU'3!sU+!#9s%uO2Q1t!sc$2!{s'S1v!{v/i222r2!v%$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!{j%1R!u`$]O2S1wg00<_S1x!v%'x!v%&wQ1xQ1Pg004IS1yg00?f!{>']g00A;S1zO4S1{g00A!{Y/]Q1zg00BSO6S1|Q1xO4S1}Q1TQ1yQ1{Q!s:+~f1g00CJS20!{}%!w0$x!{x$21O3g00<ES22!w[$M!{b%!wu:g016MS23!uO%f3O3S24!xd-XO3S!uu$Q!{H':AS26!sU/7O2S28!sI'eQ27Q!|1%!w^$0!w^$2!#8x&N!u]$^!sK,Z!}w$Q!y,$g01>oS2:g01@ZS2;f0!|?$BDS2<O3S2=O1S2>!t5$tf0O1!xs&0O1Q2!#:x'!{i$2?O2pB0120!xs'i262a!{t%6i271a!s1$7Q1wg03?TS2!vC'2@!x7+2@Q1P!wC,2@O4S2A!wW0!s:%Bf1g03A>S2C!wW,2@!wW%DO3Q!wR/!vm%2=!s+$!vV2_Q16O1S2EO2Q!vR%!vO-!s<$1Z!~H'S2F!u[582gh!uP$8i291b!s1$9!#:|&?fMfKO2f0Q1KfNO!~g/!~,<1!~,-XO3Q!#3c&!#3^$!#3WWS!st%!#3MET!sP%pO3Q!}z1!}t%!}l%!}f%!}^+!}8'!}L7}Q1~f1Q20!uH&21!wb2!t^<Q!{|%S!{|-GQ!y|5!yv%!yq+Q!yl:2AQ2Bf1Q2C!tW'!y;4GQ!xM5!xG%!xB1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-H!x0hR!x0:H!x0FQ1?fQfO!}J%!x6GT!x6pW!x6LX!x6|U!x6YW!x6-I!x6hU!x6:I!x6H!w>PX!w>LY!w>|V!w>YX!w>-J!w>hV!w>:J!w>DQ1?fUfS!|L/!wDGZ!wDL[!wD|Y!wDY[!wD-K!wDhY!wD:K!wDF!ubJZ!ubY\!ub-L!ubhZ!ub:L!ubBQ1?fYfW!y~%!uhG\!uhY^!uh+!ueh]!ue9!tTC_!tT-!v5B]!s%$cQ1ef1f0O2Q!#Qy-2Mg03a?!#VO$\f2f1fDf0O6pB0000i2:1n!t&$:!s+$7!st&!s\$c7!sW%O3!tD-:!ur%g01EX!t4&!uE$cQ!#Ti8!s%Tg01GIS2NQ!s%812Q!sA;!sS6!#QE$2O!s,%P!s,%Q!#VD+!#VJ%2R!s93!s$US2S!w>/!v/$!s5'!v9k!ue@!u:fO2S2TO2!xr$>g00OMS2UO1g02@US2VQ1If_!yy$4S2W!z0&2g00dVS2Xg02adS2Y!#YG$!zD3Zg03df!sh%af`f3!zH$IfHf5f3Q2XQ2Yf2O1O1f0O3O:i2;2HB!zQ$;i2<2RC!s2$<i2=2cs!s2$=i2>1A!s1$>!u$%Q2UO1Q2WQ2ZQ!t|%!t6$O4!#9&3=!s+$>g01OVS2[Q1Af_!{-&Bf_f]O2S2!#]D$!}v$!s0$D!s?']!s5$E!s5'^Q1F!s2'_O2S2`O2S2aO2S2bO2fXQ2[Q2\Q2bQ1@!te&^g03fZS2cg03hTS2d!~L$4!#X,$jYS2e!sL$Q1eQ2!|f4!{k%!{A'f!x$%S2g!s,%hO2S2ig03l?S2j!s~+Q!syF2OO1S2k!y#/S2lO2S2mg03moS2n!tv/o^S2o!s{E!s++!u#&pO1S2q!t3/O1S2rO2S2sg041CS2t!u,-!t0B2NQ!ss5uO2S2vg0436S2w!ss&!w@&!tz@k!sp3xO2S2yg044gS2z!sp%!#X+&Q1Bf`f^O2fT!z+'Q2cQ2dfa!w;1aQ2iQ2jfb!s=4mQ2n!s=-o!s=&sQ2t!s=6vQ2w!s=&!t>%aQ2yQ2z!s:%!te,!t/'b!tF&c!tF1b!tF&c!t/1b!tF&!s=5!tF$c!tF-b!tF&c!tF,Q1BfdfbO2f0!t5&d!tL&e!tL1e!tL&f!t51e!tL&!s=5!tL$f!tL-e!tL&f!tL/!t,'f!t,&g!sn1f!t,&!s=5!t,$g!t,-f!t,&g!t,'Q1Bfhff!uQ-h!t3&i!st1i!t3&j!s=4!t3$j!t3-i!t3&j!t3,!sU'j!sl&k!sl1j!sl&k!sl-j!sl&!s:$!tw%lfj!tw%!s[$l!sr&m!sr1m!sr&n!sr-m!sr&n!sr'!sS'n!sS&o!sS-n!sS&!s:%1Bfpfn!tE-p!sY&q!sY-q!sY&r!s:%[!s=,!|A$s!tp+e!s=&!yS$!s=$S2{!s@0!wB$!s@&|!tw,q!uc&!s@&}!s@0!t^$!s@&~!ta2!s=%30O2S31O2S32O2S33O2fD!tl,fAp-0Q1]g01U9S34g01PQS35O1Q1>Q35O1g01V7S36Q1]f!sm$7g01W3S38Q1]!sE$WQS39g01X5S3:!s;'X`S3;g01Y?S3<Q3<g01Y_S3=g01^`S3>Q!sQ&Q3;Q!sG$Q!sB$Z?S3?!sB;cS3@!tz%^=S3AQ1]Q2SO2g01\1S3Bg01[NS3CQ1]Q13O2S3DO4g01];S3EO7g02RUS3F!t+7f3O6O7S3Gg01][S3HQ3<O1Q!tY9Q!tT'\XS3IQ1]Q!tZ%!#7m7!#9$1!s>/!s;&4O1S3J!#7I0O1S3K!s/'L!s>1MO2S3N!tB&2hO2O3S3OQ3BQ3DO4Q3EO7O8g01`N!u3,=O2S3Pg01a0f0f2g01L;Q1jQ1mO!#g+$jg01bbf0f!}k$mO3dg01c!#gE$Zf1O3O4S3Qi2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1pB012Bi2C4__p!s4%C!z5%Q!#H1$2Sf0O2!yu%R!#i#%3M!uS$S3Sf1!#J>/B!s+$Cf0Q2T!#Bk+fFO3S3Ti2D7__arith!tR$D!st-XQ2Y!}K'!vh$U!#CT0e!#jI&cQ!sA4!~;&{Q33g046^S3!|z$pfr!~3/f=fZfYfFQ2ig00LHS3W!y+$5O1S3XQ2Xg01O6S3YQ19!~f'2O!um$Zg01K]S3[g007[S3\Q3YQ3\g048NS3]g00^=S3^g00]^S3_Q!s%~!s%V^!vo%`O1S3aO1S3b!{41!s$MS3c!s95d!s95eO2S3fO2S3gQ3\!x$'iQ3WQ!w0$f0!vv%h!x71!#Oz$S3iQ3[Q3\Q3eQ3i!zJ&34Q!#5O-Q37Q!#5;%Q39!~g9GQ!#31FQ!#3+%Og01_kS3j!#3:+3XO2S3k!#3H52pO1S3lO1S3m!ui%n!~I%oO3!~K2Q3PQ3Q!}K%!}?%!}6%!}-%!|~0!|m,S!vI&3nO2S3p!}5%!|u5Q3T!|W1!s^'2XQ3e!w&%q!|V:iQ!sA53gg048jS3r!wB$^O2S3sO6Q!{z$g049IS3t!x@$9!{e$22OS3uftg049eft!xH+O2i2E1i!uS$ES3vQ3fO4O2g04;OS3w!sh'!s>&6!ta-Z!~933O:!~;$|Q32Q!~60!#=%&f9!~6'm!ut-!}|%n!}|/x!ym'!zS/mQ!zD;y!zD-y!zD~!zD0!s+%!#97'lO2O3Q!ylj!#6h%lO2S3zQ!ylNzQ!y\<m!y\8Q!yL,Q!yG00V9S3{g04;n!yE/1!y@'|!y@&Q!y;,|!y;2mQ3x!y;;}Q31g04=WS3}!y@-!#C%&f5!y@'s!y:'<!#CD&2O1S3~!xa'Y!s+$]Q3^Q3cO2S40O2S41!yN-s!u4+!yR642!so'cQ42!yR~!yR?r!yR%!#4j'7O1S43O2S44!yeorO2S45Q43!yeK45!wC$cO1S46!ym:sQ!sA541Q3rQ3c!#4F$47!yx&<!yx'<!#=$$?FS48g04A1!yx749Q40!yx/<Q!s9'!yx+sQ3~!yx;~Q30Q!ys0!#I\&f1!ys'v!ys-w!ys+4:!y&&!y]0v!y]@;!y]-;!y]~!y]?u!y]$!yJquO2S4<!yJO<Q!yB<v!yB9!y79Q!y2$B^!y28=!y25=!y22vQ4:!y26fD!#O>+f0!wp~!wp?x!~O-2EO2S4>!w{oxO2S4?!t$$!w{J?!#IM&z!#IM'4@!x4:yQ!sA4O4!s$,Q1BfsfqO2ei2F2C6!tx$Fi2G2C5!s2$G!#nE$n20010!s#$12!s/&i2H1H!sK$Hi2I2C4!s2$I!sW+1!sW3!sR'J2C3!s2$J!sREK2C!}m%K!sREL2C!z2%L!sR=Q2[!#g/&2aQ1!#fD,4DIS4Ag01P1S4BQ2Ug00TQS4CQ3{Q1ZO1O1Q34Q2UO1O3S4D!#X2%!se+FES4EQ!s`&4HFS4FQ48!s`6G!s`3InS4H!s`'25dS4I!tB$a!s`3J!s`3K`S4K!s`%Q!s[$g04M^S4L!s`3M!#dd,4L!sX+g04O^!y0'!sW0N!#_v+Cf^O1fP!sf&`Q4AQ!ut1aQ4EQ!uM1aQ4HQ!t~1aQ4KQ!tW-a!tW$N!#a-/!s?$b!su5b!su5b!su2b!su/Q1CfbO1f0!sC&d!sy5e!sy5e!sy2e!sy1!sM'f!s`5f!s`2f!s`,Q1Cff!tY-h!sd5i!sd2i!sd/!sK'j!sK2j!sK'Q1Cfj!t/-l!sO2m!sO'S4O!#`;+m!x55m!vC'S4P!s<0!t~%S4Q!s<0!t3%S4RQ4OO2S4SO2S4TO2f@!t%%f=!#7V~!#7V-!#PU4NQ12Q!#\214UO2!sR-4O1S4V!#8%$!#7qc4UQ4V!#7f:!#ZS2BO3S4W!#7y0U!#7y%4D!tz%X!#7u84AQ!sA4!#ZD$4PQ4Tf@!x1%f9!wA~!wA8!#a--!#`z-3KO1S4YO1S4ZO!#Wt04[!wV03O1O2S4\!wVi[!sz,!#<C9!wH3[!wH'G!tl%]!wH:EQ!sA4!wH&QQ4Sf@!|=%f5!{c~!{cG!wK%4YO!#\324^O2Q3k!w,i^Q3X!w$L^!w$'J!tW%_!w$:HQ!sA4!w$&RQ4Of@!#4%$f1!w$~!w$A!#iF1!s8/2NQ16!w:3!wF1`!wFn`!wFO`!wF'M!tW%a!wF:KQ!sA4O4f@!#9=$!#HT~!#HT0!{?7!w:%!#3Q4b!vrnb!vrOb!vr'N!tW%c!vr:LQ!sA4!#HS+i2M2G!#H=$Mi2N2G!#Gp$N!#HI<!#Fp&O2G!#Gp$O!sREP2G!#Gp$P!#GpDQ2G!#Gp$Q!#Gp@2]Q2`Q1y!$<o5y!$<o1a!$<o'fOf2!s}$3!#DK,g00bnS4dfbf2O2S4e!#FT02Ck!#E}'O1S4f!sE-ufbg02EVS4g!$fe$O1!sD'C!sc%G@S4h!$4:%1Q4DO3!s$$4Q1!z/$!$:Q%Z!$;v$Yf0g00FmO!tV$i!to&!x5$1eQ4dfdf4O2S4jg00J\S4kO2Q3Wg00Lef1O2S4lO2g00R^S4mfdg02HlS4nfdg00HWS4of4!sn$kQ4lO2S4p!#F}$!$4G&i2R1k!z'$R!v9'!sU$e!#40212Q!$:\0S4qO2!#Jd'J\Q3cg02LDQ3!z-$!#IS-r!#FQ2bQ4dfcf3O2S4s!v['!w&1cQ4gf2!v}5Q4h!$7S$!vx7!v]+d!v],ef5O2S4tQ!vX$4lO2Q4mfeQ4nfeQ4of5Q!v23!v,0b!sm$sQ!ud%!u@$g02<QS4ufdfbf4f3O4!#Io-t!uF9eQ4gf4!uF94!uFDg!uF,hf8O2!uC1hQ4nfhQ4of8!uCA!sj'ff6O2S4v!uL/!tA3h!tA,if9O2S4w!tD1iQ4nfiQ4of9!tDAf!sm&gf7O2S4x!tD,Q4ufhfff8f7!vc$!tN/j!tN,kf;O2S4y!tN1kQ4nfkQ4of;!tNAi!sm&jf:O2!tK,g012afkf;f:fdf9O5!$GJJ!$jI&<O3Q1Vfl!$Kl+4z!sa']Q4dflf<O2S4{Q!$ht,6!sc,S4|O2O3S4}!~q+Q4|O2S4~!s7'eQ4|!$jE$!$j^3!s?'!$j^&2>!sE$YQ1Z!t;&O2S50!sZ0!tS&!s^-c!tj/9!#9%0S51!vt%S5!v{%!s$$pB!$J+$!vLS=!vL%m!vL,53!vL0mf=O2S54!vL7=O3S55!vL$56!vL,55O2S57!vL,55!vL:!s?'!ul$!uE5Q4ufmfkf=f<!zG%!uLK?!uL%o!uL-8!uL0o!$~}$!uI5?O3S59!uI%:!uI-9O2S5;!uI-9!uI;9!uI:!u1J@!u1%p!$X0'S5<!u10p!%$Z$!$zW&!u1,@O3S5=!u1%>!u1-!x-$?!u1-=!tp&g!u13=!$rZ5Q2:Q2;!t8%<O3S5@O!$F|$!$G4$bQ1i!uZ,!u^$4ufqfofAf@!w{%!ujEB!uj%r!uj%WQ1Mf3!u>%A!uq0s!%&S$!uq$4!uq/CO3S5B!sY%C!uq-BO2S5D!uq-B!$uY-4O1O1S5E!u}3B!u}=4!u}+F!u}&!~8'4!}R%G!sq0!tv&!~864O1Q!tH%!~8/H!vi2!us/t!%+}$!$||'!us+DO3S5I!us%J!us-IO2S5K!us-I!tW&r!ug3I!ug=5!ug+L!ug25!u%%M!ug35!ug4s!u[1N!yD3ufsfEfD!yD+!ue$v!%/5$!ue$7!ue/FO!y2&O!ub,!sC+GO3S5PO2S5Q!uo-P!xd/!%+h$5R!u{3P!u{=8!u{+S!u{28!uI%T!u{38!u{/S5U!xg,8O1Q!tK%!v2/V!xe4!uN1HO3S5WO2S5X!uN-W!uN/9!uN%Y!uN3W!uN=9!uN+Z!uN29!te%[!uN39!{499O1Q!tH%!uK/\!xU1yfwfIfH!xU%!uU1JO3!um,e!s>,KO3S5]!u\/<!u\%^!u\3]!u\=<!u\&!uY2<!ts%_!uY3<!x%1`!u\,<O1Q!tH%!u\/a!x#5!u8-LO3S5b!u8/=!u8%c!u83b!u8==!u89=!tO%d!u83=!wk9=O1Q5!#Q61S5e!wi/}f{fMfL!wi+!u?-NO3S5f!u?/?!u?%!#9<2!sX+OO3S5h!uL=@!uL9@!tf%i!uL3@!uL9!s=$!t^$@!t^%j!uX3k!we0!tu4PO3S5l!tu=A!tu9A!t'%m!tu3A!tu9A!tu+A!tu%n!tu3o!wM+p+01Bp+01@fQfP!#5m,!u,/RO3S5p!u,=D!u,9D!t;%q!u,3D!u,9D!u,+!#ha$5r!u,3s!vz-!tM-E!tM9E!s[%t!tM3E!tM9E!tM+EO1O!$ay25u!vO-Fp+01DfUfT!vO%!tZ-G!tZ9H!sk%v!tZ3H!tZ9H!tZ+H!v%%w!t]3x!v#+!t1'I!s?%y!t13I!t19I!t1+I!ue7z!uc+Jp+01HfYfX!uc%!t>'K!sO%{!t>3L!t>9L!t>+L!t>7|O2!so3M!so9M!so+M!so5!u&&Np+01Lf]f\!{811[fO!s|9P!s|+P!s|6!#ts&p+01OQ4dp+01Qf`O2S5}!#UC7!sG$Q4gf_O!#UF7_O!#UF0S5~!#UI3!sj%1!#Ra%p+01SfbO!#UO,S60Q4m!s?$Q4n!s-&ofb!#Rj%S61O2S6!#Rp1S63!uB/1eQ5}Q4qO2S64Q4rO4S65O2faQ5}Q5~fZ!vX$!s%-4BQ35g01Q=S66g01QiS67!$So$RRS68Q1]Q3aO2Q!s<$Q!s7&`!s73!$KT%2!s6'^O2!u~$69O3S6:g01TMS6;!#\4$35O1O3S6<!$X<,UYS6=!sw$!s+$!$XH$4O2S6>f2g01VUS6?Q1]O1O4f1!sL05O2S6@f3Q!sG+S6AO4S6B!#gwC!#glECQ1]Q!$hA&2S6C!s9'fO2S6D!#gY%!$XM$2!sL+E!#gi%S6F!#i&+!tSb1!v,$G!#iO&aO2S6H!tN%6!#i%&S6I!t>aDg02QnS6J!tI&6CQ6GO3!t,+K!#kIOD!#kL+3mO1S6LO2O3S6M!u'$!vC'O8O8!#k2Bi2S4__x!#U4$Si2T4__x!#i1$Ti2U4__x!#ik$Ui2V4__x!#j,$VQ!{V21cQ1ef2f4!$XH%6N!s9&4!vp$!yc%O!#3i$f2!s?$f!#WM$6P!sP&3Q6LO!sh$!}?+!s+/!#lZ&S!s+$T!s+$U!s+$Vf0!#4C%RO1O1S6Q!#=&+aO3Q1[fRO1!#4X+!#3,%RfaO2f1fBfJO8S6R!#mW/5}!#mW%5~!#5?4!#uM%63Q65Q1]Q4ifcQ60Q62fX!#k^$!#n{%!~s7Q66Q!~i'S;!s-&d!x<&2gO1S6S!~O,bO2O3Q6:O3Q!~E1!#r>'!~=/6>f2!}t&6O2!~0%AO4!}fD!$cG7Q!$b<98O6!zcA6Eg01_DS6T!$#n/!#s0$3lO!#j6&6UO2!zi'7!~,f6G!#3J&pO2S6V!}z&C!t2&!t0gDQ!~y+V!s}hDQ!~q,GQ6D!~q+!$@gT6MQ!$Z'-6SO2S6WQ6EO3O3Q6W!v,2!~|%!#w2GS!~n%!~f%!~^%i2W4__x!$?>$W!s+$C!{[91@f6Q1Yf1Q!x^$!%VP%f4f6O2!%gC$!s6$6!#3-$7O!%NG%f3!s<$f7!{g$!#?g%e!#3X$6LO2Q3WQ6Sf5!sy$6SO2!%g$8!#3EF!s+$W!s+$C!#Rg&f2O2S6X!#3^%TO!#`e/c!#3[$T!#3[-f2!#3]%TfcO2f1f3fDfLO;!#3\/60Q2XQ3d!#3W3!sF02Y!#AZ2Sg024:Q61!#A]0!sE/7L!sE@96!sE4!#w&$0YO!s@%1!s@4Wd!s@4!#xC%:_!s@,!#tm'!s$-1!uWD62!#6U7i2X2Hk!ye$X!s+$RfaQ64Q4rfU!yo3!#@v+Q!#?yD!#>nD!#=xD!#=;Q!#=A04q!$O~/!#=;O!};;!v04NQ6OQ!#<?&!#<B$!#q|$3!#<GXQ!#;\164!z^'r!x,8!$%k$Y3RB!%2%$Yi2Z4RBAL!s4$Z!$%BD[3RB!s3%[!sSE\2NK!s2$\!sRE]3Sa!tT%]!$&DD^3Sa!$&E$^!sSE_3Sa!s3%_!sSE`2Ca!s2$`!sREa3Hr!sS%a!sSEb2!sR&b!sR%i2c1x!sW112c000i2d1e!xC$di2e2A!#Cr$ei2f2A!#D4$f!t<Eg2A!v>%g!sR?2120i2h2H!th%h!s+$!#9$$7Q2]eQ2[Q2^Q2_Q1y!%BB5y!%BB1a!%BB'fK!$-#'22Q1<!s%$!$%i,s!$%W0g04QFS6Y!$%\2Ff0!#4n-S6Z!$#8$NQ1]g04S0S6[g04SNS6\Q1;!$,\$_Q2PO1S6]O2S6^g04T8S6_!t%$3O2i2i2w8!uY$i!#xH%!tl1cQ4j!tl0dQ6Y!%k1$O1Q!tP/Q6^Q6_!sA$3!#v|%ig03FoS6`!$&//!t,/eQ4v!t,0fQ6Y!%ki%!t,85!t,%Q!$L`-x!sh0gQ6Yf6!vX3!#8H2!s|+[Q!vK%1O2Q6]O2Q6_!sd$3Q6`!$$Q/!$%s&4w!t=0iQ6Y!#l2$!t=/3!t=C4!t=-9O1O3g01N\!wD3jQ4{!t<0lQ6Yf;!v==;!wD/f5!$M}+iQ4y!sp0kQ6Yf:!u-35!u-C5!u--:!u-%3Dn!$&K;!$%n$!$%>$!%iM$!$%91!%iE,!#[m,!s?'!#bt&50Q51O2S6!#jH,!$$?9!$#b$!$#2$!t@%!$#,1!t@9!s?'!t@$!t57!vf&kQ54!vf0mQ6Y!#lw$!vf/7!vf3!$#a'!$#+$!#~W$!tn&!#~R0!tn:9!tn<!sj$!yK$!#}J$5@!s+$!#}E0!sc%!#}E5!w-01\!#|z1!ul&oQ4dfqfAO2!ur0qQ6Y!#k3$!ur/;!ur6!#|t$!#|G$5F!s+$!#|B0!tU$!#|66!xv1GQ!#{#0!s;$J!s+$L!s+$!#zK0!sc%!#zK5!s|1MQ!#yH-!uj&sQ4dfufE!uj2uQ6Y!#iy$!uj/?!uj7O!t'$S!s+$!#yB0!ud%!#y65!tf1TQ!#w|-!s9$Z!s+$!#wh0!st%!#w\5!st1[Q!#vM+!uZ&wQ4dfyfI!uZ2yQ6Y!#iR$!uZ/C!{:7!#j?&;!#j?%!tg'ZQ5]!t_&!tu%!$i%$Q!#vu6!tu1_Q!#uf+!st-b!st0b!st&!#uY5!st1dQ!#tM&!ui&{Q4df}fM!ui2}Q6YfL!ui3G!ui7!t^%f!t^0h!t^&j!t^3h!t^2iQ!#sS&!sd-l!sd&n!sd3l!sd2mQ!#rB$!#fi+@!#O+%BfQ!uH1!s;$Q6YfP!uK3K!uK:eQ5p!t>&fQ1dfC!#XC$b!tc2!#Pd'SO3!tm2qQ!#r&$!sV9T!sV4tQ5u!uC/D!uC&FfU!uC5FQ6YfT!uC3O!zS9!tI2V!tI4vQ5x!tw%5yQ5z!tR,H!tR&JfY!tR5JQ6YfX!tR3S!~[7{Q5|f]!ss&Mf\O2S6c!sv3MQ6Yf[!sv3V!sv1S6df!&+1$!#P[9!#_7-!#iq$f2Q6>O4S6e!#jB13O2S6ff5Q6@O4!#_OE!#\QG!#][%OO2S6g!#P=1!#][fVQ!$u?&6g!#][sDQ6V!#][X!#iK-JO1S6h!$fC&!#S3z!}\$f4!{1$!#Bh$!#hZ,h!#hZaN!#[z0]!#[z$N!#hW5Nf]O2f1f:fFO8!#Sv0c!#X}&d!#Sv7!uP$Y!s+$!#ScC!s+$!#S\Ej3Sb!#S0$j!sSEk3Sb!#Op$k!#PDDl3Sb!s3%l!sSEm2Cb!s2$m!sREn3Hr!sS%n!sSEo2!sR&o!sR7!#S'$!#R~$f0!#Wv$p3H!#O:%pi2q1R!s1$q!w6Hi!t2B0i2r2H!t^%r!s+$!t7%9Q2^e!yP$!&$5Ca!%mZ+5@fK!%eK%0O4Q1@g04UhS6i!#Rv$1[f2!#}V'!#_f$4!{v'!#>V%!#qr$j!#f-$5E!#9s$Ng04WMS6kg04Y:S6lg03Q9S6m!$R=$!&OM$4ZgS6nf1O1O3!tH%\TS6o!$QM'1[f6O1f3!#8S$1<Q48!t\$34Q1<O1S6pO3S6q!#}u$6XQ1Yf2Q1_Q1`O1S6rO2O2S6s!}F1i2s1v!},$si2t1o!s1$t!#9}$!uk%cQ!&?`&u!ub/!uX'1r!uX&Q6kQ6lQ6m!$SB$f2O2Q!uD-Q!u?%!$Us$[f7!u?&!t}$!tc3!t^%!tY%g04^<S6tfefcf5f4O4f0!th&!so$5O!tR$!th65R!th4jf:!th<!$Tr$[f:!thKfEf8f7f6!#E8%!$-+&7!#3k$!$,807!$+:0!#Dq&1d!sU-c!v9,!yw&7!#@}$u!#4c0!t#$jQ1kQ!&GB$7O1Q6uO3Q!&G=-Q!#H{$1@Q5U!t>08!t>'5V!so3!$Bc%!so/Q6tfjfhf:f9!$0b0:!u\7;!u\<;!u\4;!u\+;!u\%v!u\A;O1Q6v!tk11@Q5`!t60<!uT+a!sg3!$@6%!sg,Q6tfnflf>f=!$123>!u@<?!u@4?O1Q!$>-$!u4=!sJ&!tK-!sz/@!u++k!s_3@O1Q5j!s_+Q6tfrfpfBfA!#Ip,1dfB!te4CO1Q!#GP$!te=!sJ&!t++1@Q5s!sK3DO1Q5r!sK&Q6tfvftfFfE!#Ht,1[fF!x>+F!#<V4!sy3G!sS+GO!}=&mO3Q2[!~8&wQ!$9Q%5w!#3z7!sa$!%]y$2O2S6w!~D0|fL!~D2S6xQ!~G+!$]y&L!~G%S6y!#44G`=Q1Ifx!tj/fBf_O!%~I&6wQ6xfE!#93/!t@&|Q!t2/!s>,}Q!$8w'f4!#7|-3O1Q6pO!$e3&cQ1Z!#x6$Yf3Q!#7p$!sl5NO1f5!sl/4!sl64!sl%4!sl&O2f0!sm%!#Nx$!sp%OO1f6!sp/5!sp66!sp%6!t^'2[!so,A!so&QO1f8O2S6z!sr,7!sr&S6{!su/7!su%7!su&g04an!te'p!$D%&AQ6zQ6{f1fifUQ6z!%F4+6{O2O1S6|!#|02!$+_+9!$+,Aef1Q6f!$'qr6!$'qDQ6T!$%B+!#Kfg3!#Ja$!$'B9!#vwM6EO3Q!%,O&!$%-/!#J`W!$$n4@f4!~2$!&hS$!#3U$f!{t$!$$g+!$5,$!s5$!%-7'!#Ju4!#Jo<!$#x+9O2Q6Q!$#X,9Q!$4H$f7f;O7!#JW0zQ6|!#4u0eO3O9f0O4i2u2Hv!uI$ui2v2Bt!s2$v!#FO11!#r%17i2w2Hc!sR$wi2x2Ho!s2$x!s+$!&'5$tO4i2y2_!#F{$yi2z2!#xX%z!#JjD{2L!s2%{!sRE|3!#yK&|!sSE}2!#yJ%}!#J<>2127!sL$;i2~3HW!#H]$~!sY=i302r!s_$3!t,%Xi312H!s^$3!#M'$!s>%1Q2_!$~T-322TC!s^$2i335ATOPR!s5$3i341D!s1$4i352WG!sr$5i362W!z[$36!t^'1!#LO:372DJ!sR$7!sRE82WR!sR$8!sRE94Hre!xV$39!vgBHi3:2HW!sR$:i3;2WM!s2$;i3<2M!|]$3<i3=2S!y@$3=i3>2G!tX%>!x?D3?2A!sR%?!sRE@2G!y?$3@!sREA2CX!sR$A!sREB2WF!sR$B!sREC1!v%%Ci3D2m'!s2$Di3E1m!s1$Ei3F2s!}<$3Fo").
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
