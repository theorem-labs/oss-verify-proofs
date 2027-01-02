(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Export MM15.MallocRep.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Export PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImgRun.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RunHit.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocRep () := KReplay.lz_vm "#%W^I99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!v3~loc4aptr!w?~!t2$meta00!ub<3nat!sE/!w94Z00C;!tquUnpW7PlainS8:R!tz%Rep7CANSEC15rmrepC:!tGt!v5'MM159!tE+9meta_slot!vG25Logic2ex00!wo~!wo$are!wo5!tN%3and!sA:2eq00C3!|c%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!xs>N00C!}o&7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!}j~lloc7s_areasK!#3CB1C56Stdlib6ZArith6BinInt1Z2le!#59=Z!s`@t!uU~lloc6NSLOTS!#5O~!{R$add!u\<3add!tO~lloc8AREA_HDR!tS=mul!tS~lloc9META_SIZE!tT=pow!yB@2!#4Du3Lib5Cells4cell!#;Mw!t2,7cell_at!#8:~!#8:/:meta_cellsK!v[~!v[&2!uN~!uN12wz!#5R~loc7m_freed!t5~!t5&avail!#@B;4list!zU~ells8!zU$upd!#<d8or!#E~-!#B262!sEA1!#58~loc8upd_metaC4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_mem!w0z3Mem2wa!#9c~loc4conc!#6`;6of_nat!uX~3le4!#Gh~!#Gh9;rregions_wf!tM~!tM;9rmrep_ctx!tK~!tK;=!tK%globals!wC~!wC=!tO$area!tM~!tM<<!uv&roup!tN~!tNCshadow!tN~!tN;:rarea_conc!#W~~loc6!|s%00C!#8<;fs!#I'~lloc9s_!~J&!#J<~!ud$_base!ub=sn!#>[~lloc;round_up_pg!t9~lloc5r_len!#90<moduloC!#T_7not!z8~!tl%kind!#]:~!xa'kindK!uC~!uC,3!#<uy8RunConst4ATOP!t3v6Common7RunDraw:atop_range!#bhF1!#:@~!#:@;area_lr_lo!#Ki~!#Ki/5!t=%!|@78eq_ind_rK!#]|:1!#aD~!#aD0conc_aadd!#_?/7is_Some!tp:x01!#5o;6length!s`83and01C4!#3m%9micromega;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB5mkrel!wT9!t9%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sK69SatDivModCZ_mod_nonneg!s,&!#7g;>pow_pos!sN&!#OO74True00!sj<:pow!t6C7div_mo!#^/=div!sC<=mod!tt$bound!sMAneg!sM25!w0%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v6=1!#7Vy9LiaTuning9zify_done!#Ud;:comparison!wo>7!sL%e!#TD;!#VS$2I!yu5:ZM!zM,!s|$!u`$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL5!sOK7!uFN1!vfB1!sr66VarMap1t03!sD@2!sD@1I!sD?!wZ75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#]9<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!yLF3Op2!wg8!sp23K!urA1!#p0C2!t3E1!t}I5!vfF5!t<E5!x\<8B!sm&!sH6!|1-CZ!sT$Checker_sou!y9?bool!#a|=!sF%1!t@A=!t@0!sR6!|%&4fi!#NYw!#]{&:!#@o$_le4!#D|~!#D|0wr_in!#\M~!#\M@ctx_ex!#ON~!uk$mctx!#OM~!s>$3!#`7~!#`7<?!vh,frame!tQ~!tQ;C!#ab/!tU&!xA~loc4optr!#rv~!#rv0pw!#Uz~loc6m_prev!#vL~!#vL%1!u@~!u@&nex!#`>~lloc5m_mem!$4K~!$4K5word!#lv~!#lv;area_rep!$3k0decide!s:0:!s:%_re!#xI26Specif7sum!#;{$!#Qk76!#VA$!sB87f_equal!#;Iy4Step8rw!$#=$!#vqJ3Run<run_segments!y%v!wf04PImg5psegsC8!z<uRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!#bi~onst6SECRET!#5#~loc6a!#5#~!#5#&8a_nslot!#n>~lloc<get_meta_rec!#9e~!#9e%5!#FJ~!#FJ0zeros!#4L~>!#4L&!#@q%!#JI4!#_R-7!#bN%!sMB8or!#bI&!#6s6iff_sym!#Z324Znat5Nat2Z7inj!t6$!sI=9i!#`0&!#WFM3!#PGC!#XC%4!#O}=3Pol!#Q~-!$<-53!#Q0E7!#Q{H!#UcF6!sJF3!#cO75False!#W87!#Rd17C!|g~s:!zB%siz!#H4~!#4C$ptr_eqb!#wh<!$K-%!}+~!}+,write!vy~ls5c!vt$!#4a~!#4a-=!v~'!#m?%!#Bp9sym!#X1A2!#pE;4and!x,=3!xJ?7eqb_neq!sG,N!sG+Nat1N!sd1!sC28!uM'!u1=prod!#tB~!#tB1@!#;A-_upd!u2<!{<&!#tT8or02I!uJA0!#wF;trans!w8<4of_N!#7n73N!#87A3N!#850!u0:!#{n~!#{n:=!#L-'_ext!v985proj2!wV<!zH+!#YU~!#YU:!u3+!#>3F9not!#=e%!$8B~!$8B:wr_in_oth!#cO7!#ym/eq_iff!#_`~loc4ghdr!#_`~!s>$8s!$<V~!$<V@>r!tI$!{D+!$,]~!$,]:!tP%conc!$>#~!$>#;!uw+!#7p~!#7p/;lr_lo!xc%!ui~!ui;@!xb-!~s&!#5&59False_in!#[z~!#[z:?r!$D$$!zV'!$Bb~loc6!t<%!~H~!~H%:get!$FR~!$FR@A!vs/!#i\z3Lib5Frame3ivl!t/~me5munch!t1~me5wmon!$:|~!$:|06W_hig!#<j~!#<j:8rstatic!#Z^~lloc;ranges_fre!#rI~!#rI:<ref_reserved!xE~!xE1?!xE%_disjoint!zq~me=!t4'_from!t9~meB!#R9'transpor!#?#~!#?#:4RCTX!#:B~!#:B;ctx_head!#lb%!w1y3Arr6u64ar!#y#~!#y#07actives!#5O~!#5O0usage!va~r5u8!v`~!v`4:unmap_seq!vc~!vc28bounces!t@~!t@2>ctx_tail!{h~!{h%@!{h%!#3o,!#F2'5Lists7ListDef3seq!#PJ'!sA%4List!$3e&!sE$!sa:ma!%+&~lloc6!|g%!to?!tS~!tS&5!|{$!ws~?!|z$!wr-!$-g~!$-g/b8!vZ~lloc9!~6+!t7~lloc7!~'&!#:w~!#:w96RMLOCK!#Ub~!#Ub:RNEED_LOCKS!#x'~!#x'%4!$&L~!$&L':RPAGE!%0t$!#IO~!#IO9RGOT_SSP!#YR~!#YR:RSSP_GUARD!#3ty!$&&'3CAN!#7b~loc6g!%%D$!#it;landC!%J{?;bv_unsign!%/%~!s>$<g_!#9b$_idx!#8:zMem5wr_a!#Z>~lloc7cellval!#Z?~!s>$9cell_rea!$nm~!uH01!wb~8bytes_a!#fU~!#fU<!#\[+!#Q;~e?!z?$!#?S,!t;~eB!vp'!t>,".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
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
(* a worker (A1) route (A) (B1): the malloc model's reserved list = the image's reservations ++ the run's vDSO pair
   in the model's (base, length) form (RunHit.vdso_resvZ = Spec/KLink vdso_resv_of unfolded) *)
Definition ref_reserved : list (Z * Z) := [(0x10000, 0x4000); (0x14000, 0xd000); (0x21000, 0x1000); (0x22000, 0x72000)] ++ RunHit.vdso_resvZ rc_inp rc_sp rc_mb.

Lemma ref_reserved_plain : ref_reserved = plain_reserved ++ RunHit.vdso_resvZ rc_inp rc_sp rc_mb.
Proof. reflexivity. Qed.

Lemma reservedZ_ref : reservedZ psegs ++ RunHit.vdso_resvZ rc_inp rc_sp rc_mb = ref_reserved.
Proof. unfold ref_reserved. f_equal; vm_compute; reflexivity. Qed.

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
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RCTX rctx_head_cells
  /\ u64arr (run_segments psegs rc_inp rc_sp rc_mb) m (RCTX + 80) (actives st)
  /\ u64arr (run_segments psegs rc_inp rc_sp rc_mb) m (RCTX + 464) (usages st)
  /\ u8arr (run_segments psegs rc_inp rc_sp rc_mb) m (RCTX + 848) (unmap_seqs st)
  /\ u8arr (run_segments psegs rc_inp rc_sp rc_mb) m (RCTX + 880) (bouncess st)
  /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (RCTX + 912) (ctx_tail_cells st).

Definition rmrep_globals : Prop :=
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RMLOCK [C4 (wz 0)]
  /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RNEED_LOCKS [C1 (b8 0)]
  /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RPAGE_SIZE [C8 (wz 4096)]
  /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RGOT_SSP [C8 (wz RSSP_GUARD)]
  /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RSSP_GUARD [C8 CAN].

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition rarea_rep (a : aptr) (ar : area) : Prop :=
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st a) [C8 (wz SECRET); C8 (pw st (a_next ar)); C4 (wz (a_nslots ar)); C4 (wz 0)]
  /\ (forall k, 0 <= k < NSLOTS ->
        rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st a + AREA_HDR + META_SIZE * k)
                 (meta_cells st (get_meta_rec st (aadd a (AREA_HDR + META_SIZE * k)))))
  /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st a + 4064) [CB 32 (zeros 32)].
Definition rmrep_areas : Prop :=
  forall a ar, (s_areas st) !! a = Some ar -> rarea_rep a ar.

(* [comment removed for export] *)
Definition rgroup_rep (b : aptr) (gh : ghdr) : Prop :=
  exists w8 : byte,
    rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st b) [C8 (pw st (g_meta gh)); C1 w8]
    /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Definition rmrep_groups : Prop :=
  forall b gh, (s_groups st) !! b = Some gh -> rgroup_rep b gh.

(* [comment removed for export] *)
Definition rshadow_rep (rid : N) (r : region) : Prop :=
  wr_at (run_segments psegs rc_inp rc_sp rc_mb) m (r_base r) (round_up_pg (r_len r))
  /\ forall o v, 0 <= o < round_up_pg (r_len r) ->
       cell_read (get_shadow st rid) o = Known v ->
       bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m (r_base r + o) [b8 v] /\ 0 <= v < 256.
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
  ov_read_bytes (run_segments psegs rc_inp rc_sp rc_mb) m (wa (r_base r + o)) 1 = Some [b8 v] /\ 0 <= v < 256.
Proof.
  intros st m rid r o v (WF & _ & _ & _ & _ & SH) Hr Hk Ho Hc.
  destruct (SH rid r Hr Hk) as [HW HB]. destruct (HB o v Ho Hc) as [Hm Hv]. split; [|exact Hv].
  rewrite <- (Z.add_0_r (r_base r + o)). apply (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) m _ [b8 v] 0 1 Hm); [lia|cbn; lia].
Qed.

(* [comment removed for export] *)
Lemma rmrep_shadow_read2 : forall st m rid r o v0 v1,
  rmrep st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o -> o + 2 <= round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v0 ->
  cell_read (get_shadow st rid) (o + 1) = Known v1 ->
  ov_read_bytes (run_segments psegs rc_inp rc_sp rc_mb) m (wa (r_base r + o)) 2 = Some [b8 v0; b8 v1] /\ 0 <= v0 < 256 /\ 0 <= v1 < 256.
Proof.
  intros st m rid r o v0 v1 MR Hr Hk Ho Ho2 H0 H1.
  pose proof MR as (WF & _ & _ & _ & _ & SH).
  destruct (SH rid r Hr Hk) as [HW HB].
  destruct (HB o v0 ltac:(lia) H0) as [B0 V0]. destruct (HB (o + 1) v1 ltac:(lia) H1) as [B1 V1].
  split; [|split; assumption].
  assert (B : bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m (r_base r + o) ([b8 v0] ++ [b8 v1])).
  { apply bytes_at_app. split; [exact B0|]. cbn [length Z.of_nat Pos.of_succ_nat].
    replace (r_base r + o + 1) with (r_base r + (o + 1)) by lia. exact B1. }
  rewrite <- (Z.add_0_r (r_base r + o)). apply (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) m _ _ 0 2 B); [lia|cbn; lia].
Qed.


(* [comment removed for export] *)
Definition rsize_classes_bytes : list byte :=
  Eval vm_compute in (match image_bytes (run_segments psegs rc_inp rc_sp rc_mb) RSIZE_CLASSES 96 with Some bs => bs | None => [] end).

Lemma rsize_classes_ro : forall m, mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m -> ro_cells (run_segments psegs rc_inp rc_sp rc_mb) m RSIZE_CLASSES [CB 96 rsize_classes_bytes].
Proof. intros m MI. apply (ro_cells_image (run_segments psegs rc_inp rc_sp rc_mb) m); [exact MI | vm_compute; reflexivity | unfold RSIZE_CLASSES; lia | unfold RSIZE_CLASSES; cbn; lia]. Qed.

Lemma rsize_classes_read : forall m sc, mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m -> 0 <= sc < 48 ->
  ov_read_bytes (run_segments psegs rc_inp rc_sp rc_mb) m (wa (RSIZE_CLASSES + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).
Proof.
  intros m sc MI Hsc.
  destruct (rsize_classes_ro m MI) as [_ B]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) m RSIZE_CLASSES rsize_classes_bytes (2 * sc) 2 B) by (cbn; lia).
  assert (Hn : exists n, sc = Z.of_nat n /\ (n < 48)%nat) by (exists (Z.to_nat sc); split; [lia|lia]).
  destruct Hn as (n & -> & Hn).
  replace (Z.to_nat (2 * Z.of_nat n)) with (2 * n)%nat by lia.
  Ltac solve_bytes := vm_compute; f_equal; repeat first [ reflexivity | apply f_equal2; [apply bv_eq; reflexivity|] ].
  do 48 (destruct n as [|n]; [solve_bytes |]). lia.
Qed.


Lemma rmrep_meta_chunk : forall st m g,
  rmrep st m -> meta_slot st g ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st g) (meta_cells st (get_meta_rec st g)).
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
  ov_read_bytes (run_segments psegs rc_inp rc_sp rc_mb) m (wa (conc st b)) 8 = Some (le8 (pw st (g_meta gh)))
  /\ exists w8 : byte, ov_read_bytes (run_segments psegs rc_inp rc_sp rc_mb) m (wa (conc st b + 8)) 1 = Some [w8] /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Proof.
  intros st m b gh MR Hb. pose proof MR as (_ & _ & _ & _ & GR & _).
  destruct (GR b gh Hb) as (w8 & RW & Hw8). split.
  - rewrite <- (Z.add_0_r (conc st b)). apply (rw_cells_read_at (run_segments psegs rc_inp rc_sp rc_mb) m _ _ 0 (C8 (pw st (g_meta gh))) 8 _ RW); reflexivity.
  - exists w8. split; [|exact Hw8].
    apply (rw_cells_read_at (run_segments psegs rc_inp rc_sp rc_mb) m _ _ 8 (C1 w8) 1 _ RW); reflexivity.
Qed.

Lemma rmrep_area_check_read : forall st m a ar,
  rmrep st m -> (s_areas st) !! a = Some ar ->
  ov_read_bytes (run_segments psegs rc_inp rc_sp rc_mb) m (wa (conc st a)) 8 = Some (le8 (wz SECRET)).
Proof.
  intros st m a ar MR Ha. pose proof MR as (_ & _ & _ & AR & _ & _).
  destruct (AR a ar Ha) as (HD & _ & _).
  rewrite <- (Z.add_0_r (conc st a)). apply (rw_cells_read_at (run_segments psegs rc_inp rc_sp rc_mb) m _ _ 0 (C8 (wz SECRET)) 8 _ HD); reflexivity.
Qed.

Lemma rmrep_ctx_secret_read : forall st m,
  rmrep st m -> ov_read_bytes (run_segments psegs rc_inp rc_sp rc_mb) m (wa RCTX) 8 = Some (le8 (rsecw st)).
Proof.
  intros st m (_ & (HD & _) & _).
  rewrite <- (Z.add_0_r RCTX). apply (rw_cells_read_at (run_segments psegs rc_inp rc_sp rc_mb) m _ _ 0 (C8 (rsecw st)) 8 _ HD); reflexivity.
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
  intros b n H. unfold ranges_free, ref_reserved in H. rewrite forallb_app in H. apply andb_prop in H as [H _].  (* a worker (B1): the image part *)
  cbn [forallb fst snd] in H.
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
  ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#787p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4g0000g001XS10g002;S11g002YS12Q!s%1g003>S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003cS1;Q10Q11Q15!s\%<O1pB1!tB%4ES1=g005iS1>Q1>!s?+7OS1?g007nS1@g008LS1Af5f4O2g00:Ef6!s1&<8S1BQ1=!s%$Bg00<RS1CQ1CQ1BQ1@Q!sd$>8S1Dg00>SS1EQ1;Q1CO1g00>mS1F!s`$Cg00?AS1GQ!t^$?Ug00@3S1Hg00@QS1I!so%@jS1JO4S1Kg00ACQ1HQ1Ig00AdS1L!t=$Jg00BBO6S1MQ1CO4S1Ng00B`S1O!t7$KQ!s?+Pf2g00C9S1Qf:O1O6g00D`S1RQ1Cf1O2S1SO3Q1DQ!u2$EBS1Tg00E^S1Uf0O2S1Vg00F<S1Wf0g00FXS1XO2O2S1YQ1EQ1=f8g00H>S1Z!t8$IbS1[g00J?S1\g00KgS1]g00LDS1^f0!sa%_O2S1`O3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2!tp$TQ1Uf3O2S1aQ1Wf3g00MmS1bg00NJS1c!yU$!yM&dQ1cQ!yD%eO2S1fO2O2Q1>!u'$;g00NhS1g!wg$PLS1hg00R1S1if:f0O2f6O2Q1RQ1gg00SeS1jg00UIS1kQ1?Q1@f6g00W5S1lf0O1!s:&0Q1lf1!s512!s513!s514!s515!s516!s517!s518!s519!s51:!s51;!s51<!s51=!s51>!s51?!s51@!s51A!s51B!s51C!s51D!s51E!s51F!s51G!s5,g00X\S1mfHO1Q1lfIO1i233n22i243n23n0112300020010124i253n21!s>$5!s>,3i263n20!s>$6!s>,5i273n19!s>$7!s>,6i283n18!s>$8!s>,7i293n17!s>$9!s>,8i2:3n16!s>$:!s>,9i2;3n15!s>$;!s>,:i2<3n14!s>$<!s>,;i2=3n1!uN%=!s>&112<i2>3n12!s>$>!s>,=i2?3n1!uf%?!s>,>i2@3n1!uf%@!s>,?i2A2n!ue%A!s=,@i2B2n!ud%B!s=,Ai2C2n!uc%C!s=,Bi2D2n!ub%D!s=,Ci2E2n!ua%E!s=,Di2F2n!u`%F!s=,Ei2G2n!u_%G!s=,Fi2H2n!u^%H!s=,Gi2I2n!u]%I!s=,Hi2J2n!u\%J!s=,Ii2K1n!s<$K!s<,JS1ni2L3off!sA$L!sA,KO1O1O2O3i2M2mrpB112M!#3;$g00ZCS1oQ!#3;%ZcS1pQ1if;f0O2f7Q1jQ1kf6!sh$3!s?%8f0!su%!so%g00\IS1qQ1EQ1?f7g00\cS1rQ!s%gg00]BS1s!#5T$tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O!s$6S22O3!u/'!tI022!sJ,3O3O2Q1Ag00]aS24f:f9f<O3g00_IS25f;g00`MS26Q1[g00akS27f<f:O2g00cOS28f8!vQ$1g00coS29Q1kf7!vs%O2!#=P$!s+5f0!#=0$Q!#='0Q1DQ!#<y+Q!#<t&Q1NQ1Pf2Q1Qf<O1O6Q!#;J'!#:r&:Q!#:=&!#:8&!#:2&!t4S3Q1Qf=!t49;Q1Zf3Q1_O2!t;7!#;:+7O2S2:Q1Wf7Q!#:h1!zN$Q1hQ1if>!zI$:!#:Y&!zQ%!#6B%:Q!#:J&n!{\<!{V/Q!{Q&Q!{L%?!t%$;!{L&:!{L,?f<!{L1Q!{G+;Q!yK-;Q!y4+Q24f>f=f@O3Q25f?Q!x}$Q27f@f>O2Q28!w]$2O1Q!xn%;!xnG!wWK5Q1Qf?!wW9=Q1Zf5!wW6!t&J6Q1Qf@!t&%RQ1Cf2O2!t12>Q1Zf6!t14!xZ,;O2S2;Q1Wf;!xZ?B!wW$>!xZ8>!xZaC!t%$?!xZ&>!xZ,Cf@!xZ;?!xZ/?!xZ1BfAfD!xZ%C!xZ,DfB!xZ%@!xZ0?!xZG!wMB8Q1QfB!wM-4!wM4@Q1Zf8!wM-!sxA9Q1QfC!sx-5!sx+!w~'1O2S2<Q1Wf1Q!#GI$!t9&AQ1Zf9Q1[Q1\Q1]Q1^!sR%=O2S2>!tN%!sm,?O2Q1Wf?!xj?F!wg$B!xj8B!xjaG!t%$C!xj&B!xj,GfD!xj;C!xj/C!xj1FfEfH!xj%G!xj,HfF!xj%D!xj0C!xjG!wj<;Q1QfE!wj-7!wj44!v{%4!wg1DQ1Zf<!wg04O2!s$$!wa'!sg'5!sg%5!sg1EQ1Zf=!sg05O2S2?O2S2@!tT+!sh$C!sh%C!xN?J!wK$F!xN8F!xNaK!t%$G!xN&F!xN,KfH!xN;G!xN/G!xN1JfIfL!xN%K!xN,LfJ!xN%H!xN0G!xNGDQ!#;0'!w&/HQ1Zf@!w&08!wk'!v|,!vR$WfF!v|?M!uy$I!v|8I!v|aN!t%$J!v|&I!v|,N!w?$!v|8J!v|/J!v|&fIQ1AfOfN!z>$g00eNS2AfPO1!s5%gMS2BfPfO!sF'iJS2CfO!sF'kKS2D!sF/mJS2E!s7%g00oJS2F!s4%!s$'!x>&OfNfQ!x>%P!x>,Q!so$28fM!x>0L!x>'f0Q2AfR!tL$Q2BfSfR!|G%2C!s<+D!s<-E!s2&2F!s/%!tS,!se$TfS!se+S!se+!s<,E!s2&2F!s/%!u80SfRfU!u8%T!u8,U!sW%8fQ!u80P!u8/BfVfU!tG+V!tG+WfV!tG+!s2%2F!s/%!u+-CfW!sW+XfW!sW+!s2%2F!s/%!tv-WfVfY!tv%X!tv,Y!sU%8fU!tv0T!tv/CfY!t9+[fZ!t9+!s2%2F!s/%!th+Df\f[!sK+!s2%2F!s/%!t\+[fZf]!t\%\!t\,]!sS%8fY!t\0X!t\/Df^f]!t,+_f^!t,%!s/$!s=+`f_!s=%!s/%!tB%_f^fa!tB%`!tB,a!sQ%8f]!tB0\!tB/Efbfa!sw%cfbO2g011JS2GfdfZfVfAfNO5Q1Bg013HS2HQ2HQ!#=u'2H!#91%!s=%G!#_E$Q1LQ2HO4S2IQ1O!s:3Jg0150S2K!s?$@f[O3S2Lg015MS2Mfe!#9k&2Hf0O2S2N!#4B%EQ1@Q27fe!wG%[g0176S2Of0O1g018\S2P!sy/Q!#4|/Q2Q!v_%1T!v:$QQ!#]y%!s%28!v9$!s$+S2RO2S2Sg0199S2Tg01:dS2Uf0!sD%!{3&!tk$g01<IS2WQ2QQ!s]%XQ1U!tR$g01<iS2YQ1Eg01=BS2Zg01>iS2[!u5&@OS2\O3S2]!zM%1W!u'$!uT$O2S2^!uz-W!s>&!t4$!t1&!uL%!s=&VO2S2_g01B6S2`p,2rc!sl%a!{1%S2b!|~'O2i2N1!#a\$NO2Q1BQ!xR@2IQ2JQ!x'+!u%$cQ2Mff!w~$!wt4ff\!wt$!tj+P!s`/d!wj2d!wj0d!uW%!w'0!ut$!s?%S2e!us%!uD/!u?%!{{&dfcff!{{%e!{{,ffd!{{%b!{{0a!{{/!uvK^O3S2fQ2Mfh!uv9h!}z$!uv6!s`$g!uv2g!uv0g!uv;!s?%S2h!uv5!u-J_O3S2iQ2Mfi!|~-!y:$j!u82i!#3l$!u8$1!u8/!sj$k!u82k!u80k!u8&TQ2Uf!|_&l!uD3!sK%S2m!|<'Q!|7$Q2ZQ2[!tA%!yC$n!|$21!{:%o!st1!ts&!|$5!s=$lO2Q!{x0p!{x'q!v`,!yR$hfgfj!yR%i!yR,jfh!yR%f!yR0e!yR-!wDFaO3S2rQ2Mfk!wD-3O2S2s!wD2lfb!wD+4!wD/bO3S2t!wD2t!wD0t!wD/4!wD%u!wD3!sK%S2v!wD84!wD+w!wD24!v^%x!wD34!wD9!s=$uO2S2y!wG1z!wG'{!{%3!uv$mfc!uv+5!uv/cO3S2|!uv2|!uv0|!uv/!#tz$2}!uv3!sK%S2~!uv85!uv'30!uv25!u5$31!uv35!uv/S32!uy,!s@$}O2S33!uy03!#M7%S35!z@0lfkfn!z@%m!z@,nf!{&$8fj!z@0i!z@2!v[$ofe!v[+7!v[/eO3S36!v[2!sC'fO3S37!vh/37!vC%38!vk&8!vk$39!vk2!sN&!vh88!vh+:!vh28!u|%;!vh38!y`98O1Q!tH$!vb0<!vb'=!y[-!uN1gO3S3>!uN0>!y8/9!uK%?!uK3!sK%S3@!uN89!uN+A!uN29!th%B!uN39!uN99O1Q!tK$!uN0C!uN'D!y0-pfofr!y0%q!y0,rfp!y0%n!y00m!y0/!v01iO3S3E!|B0!sA'jO3S3F!v=/<!v=%G!v=3!sK%S3H!v=8<!v=&!v:2<!uT%I!v:3<!v:9<O1Q!tH$!v:0J!v:'K!x`/!u;-kO3S3L!u;/=!u;%M!u;3!sK%S3N!u;8=!u;9=!tU%O!u;3=!u;9=O1Q!tH$!u;0P!u;'Q!xM+tfsfv!xM%u!xM,vft!xM%r!xM0q!xM2!uu-mO3S3R!uu/?!uu%S!uu2!sX+nO3S3T!v&&U!v&8@!v&9@!uD%V!v&3@!v&9!s=$!ta$@!ta%W!v63X!v6'Y!t{;oO3S3Z!t{&[!t{8A!t{+S3\!t~0A!t4%]!t~3A!t~9A!t~+A!t~%^!t~3_!t~'`!x4&xfwfz!x4%y!x4,zfx!x4%v!x40u!#7e4!u`-qO3!#6W<D!wW9D!te%a!uW3D!uW9D!uW+D!tY$!uT2!#E8%S3c!tM3E!w%-d!tP0E!sm$!tM2E!tM9E!tM+E!tM5!tH%e!vv&|f{f~!vv%}!vv,~f|!vv%z!vv0y!vv-!u+/G!u+&S3fO1S3g!u/0H!u/7H!u/9H!u/+H!u/%S3h!u25i!t-0I!t-7I!t-9I!t-+I!t-'j!t-1!v5%p+01Ap+01@p+01C!v>$p+01B!vA+!s>$!sM$!vG%~!vG0}!z?/!tw'K!tw7L!tw9L!tw+L!tw'k!tw3!so1M!so9M!so+M!so'l!so/!uf,Ep+01Dp+01G!uf+F!uf0G!sM$!uf$!v5%!ui-!v<$!},8OfO!ti9P!ti+P!ti'm!ti/g01C[!s4&!ud$T!#Vd9!s%Tg01EHS3nQ!s%812Q!sA;!sS6!$7;$3oO1S3p!u>$1S3!#9=$!s$-S3r!s93!s$U!#3K0sQ1T!s8,!v9k!ue@!u:fS3tO2!xJ$EmS3up+01K!|U$f|fRfgftfNO7Q1Tg01GlS3v!#e{$!yF$RO!#HB+!}0%3!sq&I[S3wQ1=Q1Z!}\%!#kR-y!#3;$xO2S3y!sK$!zY%!{9$Mf0O2!{H,M!{>%2S3z!sj0!#Mm&3{O3i2O1gpB012OQ3wQ1@!se,L!{l%2Q!t<%|!sC$EQ1@f0Q!sa%P1z!sa$Pg01J9S3}Q1@Q3|O2!sh'Q3y!uI$JS!sw,Q3x!t8$!#Rf&RQ2HfSO2S3~!s;'g01LF!#`s%i2Q1o!t4$Qg01L[S40!#\t&E!sk2TO2S41Q2NO3i2R1x!s\$RfSQ3}!sP+3~O2O4!#T+:!uh%3Q2!vY$LO1O6fOO6O4O6p+01JfpO6!w80!uI$JO2Q3|O3Q!ti,D!tl0!t;=D!t;+NO1O6S42!#[m+TQ3v!#p2$!wX'N!td%!#4a&J!|I$4!#zu,[Q43Q28g01M5S44Q1<!#4~+!#8r%O1S45O2Q2_O!#Q6$UQ4!#Pj%!#^`&fT!wg$?Q1v!s+$!uC042!w4&UO2S46!tz/UO1Q!t\6!#c,$!{]&U!#5}'U!t^%S47!tW+!sR'!t[-Kg01MUS48!voJCO3S49!vr&MO1O6Q41O3S4:!tv,T!vr/!sO$KO2S4;!vu&I!te%<!u?0<Q28Q1vO1S4=!uC+T!uC+T!uC'>!vt,=O2S4?!|x$4@fP!|m,!}E&c!#4U/!#6y%4AO1S4B!s2%C!}g$!sN2!$Ga'4DO1S4EO1S4F!s7%G!~9'Q!$'@%!w]+1[f0!yL1H!uU0H!t}$Q!wR$!u&%!~7%!~r-!ue&P!w22I!t<8!t?%1[Q!u:%4Gf{!v#%J!z|3K!tV0K!tV;!#wm&!wg$!#wp,!s6&3!zF3!tQ$!z2/P!}'0S4LO2Q!t\5M!t\0M!t\4fm!tE,!#yG%!#7R-E!ui0|!ui%NO2S4O!#7R2P!#7R0Pp+01F!s8%!sg+}!{q&!uR-X!uR2X!uR2GO3!sk2~!y%&!u^%M!u^%P!u^0PQ!{;-X!{;+!#t,$2!us+i2S2HGpB112S!#9%$S4Q!uK0OQ4O!uL/Op!#BB%4NO2O3S4R!#3`%22Q1?!#~t6p+01Rf0O2S4Sf1O!#~z61!#~zCS4T!#~}>p+01Sf0O2f2!t#%p!#6~%!$#'$!sE$!wi'1!$#1-!wK'Z!wK2Z!wK2IO3S4U!wN1p!#H+$!wQ&f2!tv%V!wN0V!wN/Z!wN+Z!wN4T4Hupd!te$Ti2U3Hat!s3$U!w]$LS4W!vz;Q!vz%XQ22!v{3m!#tg$O1S4YO2S4Z!vb=4S!x0$!vZ'M!s\%[!v]+R!xk$!#tN%4\!$H#+1N0S4]!vh,Y!vh2Y!vh2HO3S4^!vh5@!vh%S4_Q28Q22O1S4`O2S4aO2S4b!vr-a!#7/%c!t0/!vu$Y!yC'dO2S4e!v{$S4fO2S4g!tp44_Q4CO2S4hO2S4i!t/-hQ1cQ14O1S4jO2S4kQ!sw%l!#8V&!s<$mO2S4nO2g01N[S4oQ4bQ4fQ4iQ4ng01ODS4pQ!$@H%TQ1@f0!#@L$!s4%!#y8$OiS4qQ1Tf1f0O2O1i2V1y!sM$V!sS%S4r!u%'!s,'!#Bq$!s3$O2S4s!v/$hg01PGS4t!t@'!s%/[!tL0!s19[!sS&!t,$g01Pm!ts+QPQ1[!tp&4O2i2W1m!s]$W!#=f$S4u!vk$_!tj&4_O2S4vQ4`Q4Cg01R4S4!#?c$!t`'28Q28!tX;?!sm&!#>y&!v#'xQ22Q4C!t3'!x%$yO<S4zOBS4{O<Q4oQ!xc$Q4lQ4mQ!wE=4rQ4cQ4kQ!vN_4u!w@%Q4{Q4=Q4jQ!u\N4xQ1vQ4j!uD'jO2O<S4|OBQ4dQ4d!s>'!z6$}O<!uCA1UQ1U!sY&1UO2!t^'|O<S4~O6O6g01RYS50Q4^Q2RfMO3S51!{5&2RO2S5!#C8'WQ4!s:%!$8{&S53g01SJS54Q1dQ1eO2S55!#V6%1dO2S56!sc&1eO2!s?'f!sf,7!s/'8!sN'!s\$9g01T2S5:g01TNS5;!t,%f1O3pB0000i2X2H!$be$XS5<Q59Q5:!si'fO2S5=!$:b'!sI$>Q50Q2Of\!#U$%S5?!uM'!s;$O2Q!u_/2Of^!sP+@!$;c0S5Ag01U2S5BQ2Of]!sN+C!#\I%1@Q2RQ1UO3S5DO1S5E!s<'!s|%1[Q1]Q2Rg01USS5F!t</O2Q5@!#9~%!t:$Gg01V0S5H!tb1I!#Z<&!s4$J!#4R&!u3'_!sO+K!w>%5K!x$2Lg01VWS5M!sU1NQ1W!u4&2S5!#iI$!s7$!s~%`!sO+PO!vM$5P!sQ$!s~,Qg01W>S5R!sU1SQ5!#[<&!ug%aO!#YQ,!sc'Tg01WdS5U!sH/S5V!sc,!tU%b!sA+!s5'!sj,Xg01XJS5Yg01XfS5Z!sW1[eS5\Q5[Q5B!#9t/R!#e2%S5]Q!ww,!sG-SO3S5^!x'+Q5FQ5^!wz'2W!s3,!tY,_Q5H!s>'S5`Q!wn3!t+-TO3S5a!sP&bO2S5c!w}$b!w}2dQ5MQ!sO+eQ!wi3!sy-!z>$f!sP&g!wu&g!wu2hQ5RQ!sL+i!wl1!ss-VO3S5j!wx5kQ5UQ!s?&S5l!wo1!sf-WO3S5m!sM&nQ5m!si,oQ5YQ5ZQ!sE+peS5qQ5pf4Q3}g01ZQS5rg01[7S5s!{['O2Q5JeS5tO1S5u!vv<XO3S5v!t#&w!{r&w!sh&S5xf;Q!si%y!|Q3j!yI+zO2S5{!s`$z!s`+|f2Q5:Q59fAf0f!#:+&2S5}Q59Q5=pB1!s5$~fBQ3}Q5rQ!u2%1d!u2%6eS60O1S61Q57Q!#9_0g01[XS62g01\8S63g01\dS64g01]PS65!sI%^9S66!sW$wO2S67Q!s?+bS68!s1%_KS69Q1@Q4GO2S6:Q!sX&tO2S6;O3S6<!s9'sO2S6=O3S6>O3g01`4S6?O2Q62Q63Q64!t,%!sT'uO2S6@!s:'8!s+$!t++rQ1sO1O2S6AO3Q6=O3O3Q6?O2g01``S6BQ63O1O3O3S6CQ1o!s5$g01a@S6D!sq$D!u5%a^S6EQ1@f4O2S6Ff2g01b<S6GQ1@O1O4S6Hf1!sT%Q!sO%5O2S6If3Q!sJ-JO4S6Kg01bZS6L!s=$g01c8S6Mg01c\S6N!s;'dGS6Og01dfS6PQ6Pg01eFS6Qg01efS6RQ!sQ&Q6OQ!sG$Q!sB$fJS6S!u%%g5S6!#CM$3O2S6Ug01gXS6Vg01h?S6W!ty$!sG%!#U4%2S6X!s9&!#Ur&2S6YO3S6ZO4g01hbS6[O7S6\g01iBS6]Q6PO1Q6M!t]7Q!tt9Q!to'idS6^Q!#>N%S6_g01jGS6`Q6XO4Q!t7%aQ!t2^Q!u[&YQ!t6%!|S$6bO3S6cQ6V!ua&4DO2S6d!tA+e!tABg01jnS6f!t]V_!tD,1!y_$g!tD&!s^BgQ6`!u:&1cQ!#j~'!#ZP$O1O1S6hO2S6i!su&O7S6j!u=,!tyWU!ty$W!vd-Z!s/'!tV$4CO2S6kg01kRS6l!s?-!~>$mQ6g!|e%nO3S6oQ6kO3S6p!uf+f!x<\p!t7'jO2S6qO3!tx-XQ6dO3S6r!vvI!wV%q!xi+sO7O7O8!s$%g01l5!sd,QO2S6tg01lWf0f2!#8_$mIS6ug01miS6vO2Q1EQ!s6$nIf0f2O2Q6vO3dg01o5!x'$Uf1O3O4S6wi2Y4__ffpB212Yi2Z8__varmap!s8$Zi2[5__wit!s5$[i2\4__x1pB012\i2]4__x!#88$]i2^4__x3!s4$^i2_4__x4!s4$_i2`4__x5!s4$`Q!#8+0Q1Tf0!#MO$2O2S6xO2S6y!#CV$!s8%zQ1TQ1[f4!|J&{f6O2S6|!#:A'!%%A$Wf6Q6hO!sY$}!sB%f4!#Si'f5!s\%~!#SV-f7!sU$70O2S71!ye%7!$/[/72!xQ$!sg%8O2S73O2Q4m!#>s+!s+812\!s+$]!s+$^!s+$_!s+$`f0!#T3%oO1O1p+01V!#=9/^O3S74Q2Ofo!#R'$oO1fLfSf_p+01NO9S75i2a7__arith!w`$ai2b6__sat4!s6$bi2c!s6%3!s6$ci2d2z!sR%di2e2H0!s2$ei2f2H6!s2$f!#UO+i!#WA1iO1Q5v!#W14!$0s&76!vY&!$:}/77!vY'!sj'!un%!$<B$2S78!vh+ei2g3H1!tc%gi2h2H9!s2$hi2i2H8!s2$ii2j2H7!s2$j!u%%i2k2H5!s2$ki2l2H!uu%li2m2H!uq%mi2n2H2!s2$ni2o2H1!s2$o!uw'p1H!s1$pi2q!vR%!sS%q!s+$c!s+$bi2r!sB%!t;%rO4Q4ge!{6$T!s+$Up+01Lf1frfqO8!s9$Sp+01Mfsf2O7!s7$p!#`I$!#ds,3!#ds'4OQ4QQ!#a[+3Q!#]_64XQ23!#]S2l!#]S'79O2S7:!#]S@3Q4[O3Q!#]1+Q!#]+5!#\K%3O1S7;O2S7<O2S7=!xK-<!#\K$7>!#T&$7?!#\3$7@O2S7A!sw7!#l<'3oO1S7!#lW$7!yN$DO2S7E!t+-D!#6W$7F!t+&G!y?$S7HO2Q4oQ7=Q7@Q7EQ7H!#UG@!#[Y04sQ7<!t'$!#Wua_!s%$vQ7;Q7C!#WuQ23Q7!#Z;&!ut%IO<S7JOBS7K!#Z;$!vk$Q!uk$!uUA7>Q7F!uDc!v1%7K!#X[+!#YR&!#YG$~O6O6Q51Q53Q55Q58Q5<Q5>Q5?Q5AQ5CQ5GQ5IQ5LQ5NQ5QQ5SQ5TQ5VQ5XQ!#Pj%]Q5_Q5`Q5dQ5eQ5hQ5iQ5kQ5lQ5oQ5qQ5pQ5uQ5xQ5yQ!#Ji'}Q5~Q!#J-6Q!#GL+Q6KQ!#FB%!#Bz;\!#CDC!#CfD!#BmBQ!#@xno!#?B%!y4%LO3S7M!#@Ad7MQ!#@6'!#@$+!#?S/Q6tQ6wpB212Y!s+$Z!s+$[!yE$\!s+$]!s+$^!s+$_!s+$!#=f36yQ6zQ6|Q!#<t071!uG&N!#8s/N!#8s$!#<EcQ7!#7A$a!#7W$!#7c,d!#88$!s+$!#;'476!te&O!te0O!te&!#:B,!sg$g!s+$!#<8$i!s+$!#:%%!s+$k!s+$l!s+$m!s+$n!s+$o!tQ-!#B9$!#9T/!s+$rO4Q7A!#9JWn2001000010211000!s'$Q3zfLO6Q4;f0O6O4Q1DQ4:Q4@O2eQ!$%X1H!#73$PO2S7Qg01oTS7R!sB/O6O4g021:S7!tR%Q49!#~Y%7QO1O4Q1=!#h^&!#uV$f0O2S7TO2i2s1q!t{$s!#xX-!$9d%!$,E$!sX$O3S7Uf0O2Q7!#ts&sQ48Q2AQ7UO!$me$BQ7U!$:2%N!$:2/O!ss$!#x;'K!#?I$VO!$:5,J!u[%WO3S7XO2S7Y!sy$CQ7XO1S7Z!s4$DQ7UQ!sE%[!s7$E!s7,\Q2F!s4,]O2S7^O2S7_O2S7`O2fkQ48Q7YQ7`g022i!sR$UQ7XQ3}g024jg026P!uC$O2f0g0283Q7!xU$NQ7VQ7W!$'W/EO3S7afkf1fgO8O6!t'$ZQ7_g02:6!uk+!sa'!sQ&cO8!sO$[Q7^!%#c&!%#w;1Q1Q!wO&!sr%p+01QO3S7b!%$4,!x8$cO3g02<=S7d!st$!x8%:g02=aS7e!sl&R!sg$p!#`Q%7f!x=%e!s7$f0O2O3!%:g$3}Q1:!s?&U!t5$=!sE$!$%,&sf0!#qz%!sL'SQ6]Q1=!#x]$n10112Q00021012200i2t2q!#:w$tQ7d!tk%Q!tf+!ta$Pp!#c?%7g!tf-S!tf%!z-&1>Q3w!tD,Tg02?MS7h!#wx%7iQ1:!#B4-62Q1gg02A3S7j!u'$!s8$Q7j!tK,S!v8+UO3S7kg02BWS7l!$eB$!sY2!sE$D=S7m!sE2!#zJ'!#Su%!s=1l!s=27jQ1kg02EbS7n!sB,B!u+$O3O3O3S7oO3S7p!#\~$!tQ,!wZ%7h!tN'S7q!sE6!u4+S7r!sE6!u4,7o!t='sO3i2u1b!wl$u!w-1Q7l!w%'t!w%7Q!tS-!w,$!u-&7sO3!sv9m!sv'u!svBr!t#2!t~&!t%0}!sd3jQ7i!s40t!s40u!s4+4Y!s='9!wa/Q7n!#I-&!w\1!s$&2!xz$f!u=+f1!s1'1O6!sB'l!sB,l!sB3h!sB,h!sB+!#J,-iQ!}U&!$$G$!}U&S7v!#9z$MQ1>Q7v!#JB%2G!sJ%4f3fpf2O5!$u%R5!$=E'U!$r17!s@$!%4'$[Q!$r425O3S7w!$e/07w!#=G/!#i;$S7x!$r74!sB&!#t1$7y!$u/5O!$wHS6!uE+V!uE+S7z!uH3V!#WA$!uH56O3S7{!w7%!#Wo+Q7{O2S7}!uN-{!u2%!uK5{!uK/~!uK6g02GUS80!#43%T!#48'V!$O='U!#<1/V!sM$!#<1'R!|L$81!#<1-QO1O1S82O3f6f5O4!$w{N8O3S8!vT'X!xs<Xf8!vQ9!sf$4!xs184!xs/84!vK:!s?'1U!$w~X9O3S85!u1&YO1O6S86Q!$wz2!sC$f9!u4+!$w}/!si$7!u42!#X~/8!$lU%!$wq38!$ln-!$vP,!xI+Xp+01Wp+01Z!xI+Y!xI0Z!w:%!xI'VO!$T`1!$E$$3f:f9!xC$!v2F;O3S88!v2&[!x=%s!v/5\f<!v/+!$vh/<O3S89!v/29!v/09!v/&!$v\2!s?'!v/%!$u87p+01]f=O2S8:!tL&!$u>/=O3S8;!tL2;!tL0;!tL&!$u22!s?'!tL$!$sc'!wS+\!v-$p!#`X$!wS&]!wS0^!sM$!wS+Z!wS3!$6\$3f>f=!wS+!uJ'_!%Gd$!uG$!$t&/?O3S8<!$t&9@O3S8=!uT0=!u;%!$ss3!s?'!uT%!$rU<AO3S8!$rU/8!$rU%!$rI3!s?'!sy%D!vM1`!uL$p+01b!vM+a!vM0b!sM$!vM+^!vM3]!vM&BfA!vM%!tw1CO3S8?O2S8@!tz,!sD+DO3S8A!u/&!$q;2!s?'!u/%!$ou:EO3S8B!si&!$oi2!s?'!si%Q!up/dp+01cp+01f!up+e!up0f!sM$!up+b!#77$C!us/!%0,%fFfE!us+!tj-GO3S8D!tj&!$n^;HO!$j#-!$m1<IO3S8E!sQ/`!uE,hp+01gp+01j!uE+i!uE0j!sM$!uE+f!x73!%'u%fJfI!{^/!tO-K!tw1cQ1DQ3dQ3e!tU,lp+0!su%n!tU+m!tU0n!sM$!tU+j!vt%F!tX/i!#;,$GO3fNfM!t[$3gQ3iQ3up+021fQfPfIp+01NfOfEO7Q!#VR$IO!$]:&I!}R/Q!$]7&2IR!uL$=fR!v&%3S8Hg02IfQ1=!#Mi&=O1Q1K!sH'6!s^$J>S8IQ8HQ2YQ8!$jg$8I!sq&S!u$%3S8J!sE$JO1!v,+22!t~$p+024!v,'23!v,/!sM&O2S8K!v0%2!#G]$8L!v0/o!wb&TfS!wb+=fT!v_%3S8M!#i>$!wC$!u?'!#Q%80Q1Qp+026!#Po,UO!$QL&!#9kA1O3S8N!#9k$27!%1\,O!sh+!#6$%28f!}e$!wT$P!wT/2O3S8!sV&!#3103O3S8PO2S8Q!|W34O3S8!$xC$S8S!#o0%R!y=%TO2Q7yQ!$Xp0!$UJ$7{!#5D/2;p+02:p+02=!wU+<!wU0=!sM$!z\'29!|322!%+R$8UO3f7f\O4i2v4LRa'pB112vi2w4SaL!s4%wi2x4Sa1!s4%xi2y4Sa0!s4%yi2z3C!s]&zi2{4Hr!s4&{i2|3H!s3&|i2}2a'pB012}!xD=!xf&!xG$5!xG-T!xGJ!}I%3S8V!xJ&6!xJ-N!xJ4!}~$m!xM+OO!$Li0mO3S8W!xP6!~]$O3S8XO2!xP2!{K%3S8Y!xS&Z!xS&!#Fq%[O2!#4?4!|<%3S8\!s[&]!#4H$!xy%S!xy+S!to12!{,$^!~r&J^S8_!vv=22!vv&!%l6%!sN'!wQ+f0!w3&\O2S8`!#Qj%Qf!wJ&!uj%2S8ap+01f!#Ok%!sl&8a!sb&[!wo-!t-%!sb'oO2S8b!t>/!sC&f^O2S8cO3!{E,>!{$+@!{E+?!{E0!uu$>O2S8d!{H&!%-2$8e!{K/!%j+%!xw$f_O4!#g#$f!%^Y/8bQ8`!u&9!%iE$!tr$]O2S8fO3g02K:S8g!sR,C!s1,;!%oU$f0f0!w7$!#\L6~1!#Ru$~!t4,1O2Q8cf0!vq&!s:%f^!tb&!s5$2f_!#^0$!s7'3f`!#xB%CfaQ1C!vZ,A!v=+!$y]'2!$y]/2!sg$A!~y+?!vW%h!vW/>!zk%i!vZ%9fbO!$&a$2Q8_!tP&4!#aH2!uE'5O2Q7!x=0B!tf+D!ta+C!ta0D!sM$O2S8j!td&@!#4_2?!x:,:f1!x:$12|i303ar'pB0130!t]84O2S8kQ8k!sb$1T!uG$!tv$!~A&Q1Dg02KWS8lg02M<g02N5g02O`p,4RCa1O1g02QA!s4/Ra!s4+O4S8m!u5$!v}/9O2S8n!#_&1TA!$vm&!v|$o!#^,12Cg02UhS8pp!#5U%!#`C1g02WNS8q!sE'!#`K3UO!#[M/S8r!#[L%4Q1DQ1@Q1YQ8lQ!t~%DQ!$&w%!u+$Ep!#8~%!#Jp$=O!#Zn%2Eg02Y6S8s!s3$!$e<$2;Q2>!#ME%4!#pd,0!t+,BQ1[Q8n!$y=5!$zk0S8t!$@\$1gg02Zb!%{w03!sM,ug02\FQ8uO1O2!uZ/vO4!#Gx&!tL+C!yn/:O2S8w!vH&!w<5DQ!w7%6!w75Q!w2%!&$8$1Q!vm@E!vm0Fp+02<O2S8x!vp4FQ!vk%F!vk&<!vkDC!vk$wQ!vJ$!ug%!|l,!z-$!|q$E!|l+D!|l0!xJ$CO2S8y!|l&!%5v$8z!|o/@!|o,;p+027O4f!tR-EQ8x!vb<F!vb&8!vb<8!vbGH!vb0Ip!~U$2S8{!vb4I!vb&I!vb&?!vbDF!t#,Gp+0!sr$!vn/!t\5I!t\0Jp!vB$2S8|!t\4J!t\&J!t\&@!t\DG!t#,Hp!#:i$!t\,!xJ,!tx$!yb$I!xJ+H!xJ0!vC$GO2S8}!xJ&E!#682D!xG,?p!~D$4f0!uc3K!uc0Lp!#76&~!uc4L!uc&L!uc&B!ucDJ!t#,Kp!#9r$S90!uf-!$u9$8~!tc$!}}&!ud&L!ud0M!sj$O2S91!ud&!$xy$9!ug0!#y|$93O3S94f0!zt8!w#&!t^$!xI$MO3!{'&?!{'<?!{'-S95!{-8!u-&!#yL/2O!t0%!#<a&K!wi3J!wi%S9!sZ$1[f!#7-0!t{&!ut$!wa$OO3S97Q8sQ97!wM&E!wM$S98O2S99O2S9:!wV7Q94!$xh$!{b-!$ya/!#o`%2L!v+&>O1O2Q1:!w_,94!wT/CO2S9;!w&5f0O1Q!vB;!u^'!v=/EO2S9<!un-!u73S9=!u:/Q9;!u;$S9>!u>$S9?O2S9@!uD&uQ8_Q1?!$$012G!y2%!zA$BQ1?Q7S!uA$!#Ja-2CO3Q92!$iH&!#A1$KfnQ1vQ!$$]&!so%O6!sf&L!sf0BO3S9C!|]2JO2S9D!xp&H!zu%EQ4=O4Q48!uO,!vj7!wY&M!z_2!v|%S9FO4Q9@g02^5S9G!}'&LQ9;Q9FQ92Q93f6g02_`S9H!$}]-2!$}]$S9I!s90!sz$JO2!sQ'@!|y,Q4CO3S9K!s>47!s>$LO2S9Mg02`GS9NQ9IQ9JQ9KQ9LQ4p!$:;&EQ1?O1Q2!%+~$@O!&EQ$?g02`oS9O!t%+!#in$!wI%!%xC&1f0O3g02aL!$oF%!#Kk$!$q3&9P!u9&!tf+!$nY&p!#31+Q!$nV%4y!$km%!te;!st59Q!$;}%7IO<!%3W$nO4S9RQ!ul$aoS9!x|$JO!$kr'8!s6&O2S9TQ50!#N~/EO3S9UQ2RfFO3S9V!$ic0!sO-!sE$W!#P'$9XO2S9Y!|$%S9Z!$;S00Q!|\$1ZO!$^f%9[!sy'!s>'!$js3p+01!$kH'9\!$jv19]Q5B!sL&[!sL&!$eb,!sd+!$eY-!sz3^O2Q9\O!$e['Q5H!sJ2!$e\3!sD$!$l4'9_O2Q1WQ9_!s6$O2S9`!sq'M!sS2!$eT3!sD$!$kk'9a!#Tc$9aQ!$eK-Q5R!sP2!$j:1p+01!$kX&Q!$eC+Q5U!sC3!$j50p+01!$k8'9b!s8,!sh,YQ5Z!sP4ceQ9c!$j-1!#8G$d!wJ3!sG-PO3S9e!wS09e!sx&fO2Q2W!s6,g!wW1!s>&!$j-=2QO3S9h!se&i!wY&i!wY+j!wY,!sL&!$j$=2RO3S9!%m5%9l!w[&l!w[4!sI&!$iz:2SO3S9m!w]7!s<'!$it92TO3S9n!tO&oQ9n!wX2!sB+peQ9pQ!$iF<2UO3S9q!sT&r!v6&r!v6&Q!$i<3p+01h!xW+s!sV&s!sV&!$EN3p-!#C5$!s%=62Q63g02bTS9t!$h@&2c@S9u!s1&i!s-%dJ!$cQ&9v!$g>&|O2S9wO3S9x!$g`%!s\$Q!sH,{O2S9yO3S9z!sH:zO2S9{O3S9|!sH:xO2S9}O3S9~!sH47O3S:0!s_:vO2S:1O3S:2!sH4;O3S:!$iB&S:4!s,%!#?[$3Q!v%'Q9w!$j1&7Q!sq%6O!$j[-!$jG$9!t=$c!&c_$2S:7Q6AO3S:8!sM6!x$$:9!tH$S::!$kL0~O2S:;!tJ'y!s/'{!$kX,@O3S:<!t}%=!t}&6?!#Gm$S:>!x?%Q:>Q!$k\,!$K3+!$kT+!s+1EQ1@f9O2S:?f:!$k2+!s202!sS08O2S:@f5!$k_,:AO4f1!t,<:O2S:Bf7!sy-4!s2-3!sM&6O2S:CO4O4!$M/C!$h#92dhS:D!$K,Ubg02eLS:EQ6_!$g&&6S:F!$M0+!se@!$la$oO2S:GQ:E!$L|&!$fT$b!$m%,!y=&HO3S:I!s>-4O1S:JO2S:KO3!tO'8S:L!$N{C!s=9!u0Q4AO2S:M!u0<1!w`$NO3S:O!sY'EO2S:P!t{0Q!$lgC2f3S:R!wfVX!tj$k!$hdH!sS$7L!$l:+:S!$ol`_Q6VQ:G!$i]&:T!su`:KQ!y~/S:U!tlaU!w~-d!s/'k!x2'mQ6Y!#3:$V!ws+S:W!u8aP!u82X!v~d`Q:!$V#&S:Y!suad!v/,:MQ:G!un-Z!t$D!$tE\Y!t4+[g02fWS:\!s[7f<O6O7!}UJ_!$YR,UQ6XO3S:]!t6+^O8O8S:_!$XS&!$X[`i314__x6pB0131i324__x7!s4$2i334__x8!s4$3i344__x9!s4$4i355__x10!s5$5i364__p1!s4$6!#?nD5Dg02g;S:!#Hk%S:a!#BY$f6!#Ei'!#98$b!&PB$!sM'cQ!sP1:bf9!sF/d!#QC'f3Q4C!#wn&f3Q7CO3O2S:e!#B?$!#:p$f!sE&:Q1UO3S:g!s6&5Q1[f8Q70!#xY+f=!sJ&h!$rJ%;O2S:i!sC&;Q1[f<f=O2S:!$<U%2;!&Ph$TQ1UQ1[f:f;O!$[u1S:k!s5/!s+J!$\D=pB1131!s+$2!s+$3!s+$4!s+$5!s+$6f0Q1Wp+02SQ6hO2!#GM2[O3S:l!#@G%m!#LA+m!#E^&:n!#Es+!s;,oQ2WQ!s^+p!s1$!sI,7p+02e!t,%2S:q!tM%!#RS$a!sG1cO2S:rf;fAfGf\fZp+01Ip!$Yp&Qp+01!sN$KOE!{G$!$_#C!wF&!t2&_p+02]!#_H'[O1O!$^k~!$^k&i374cstrpB2137i385Hoff0!s5$8S:s!%_m0T!#^4/Np+02!%aB'!#U{%:t!%G/'S:uQ1bQ!&|N%8O1S:vO2S:w!#]x%KQ4]!sz&92!$om$:xQ:wO2S:y!s?-jO2S:z!s?$!$l5@:xQ:z!$l5b92Q92!#Yn%92!%Er-BQ:wQ:w!sB&!tv%{O<Q9RQ9MQ!#Y0+9TQ9VQ!#X#19[Q9]Q!%Eh$!u}%|Q!%E]':vO!%E]&!v<%!};%}!s/'~!%Dx%!%EH$:v!%EH+!u1$XS;0!%EB/!tj$;1!}P-XS;2!#XU+]!#XU9^!#XU7!%D3,9a!#XR6^!#XR?!%CL';3!u\%;!$9s$!#S&+M!#W#3!#S{,9b!#S`%b!#X=9`!#X=<!%C2';4!#X@7a!#X@<!%By';5!s8,!#X@7!sP,6eQ;6Q5B!#V;+!v}'9k!#Wx0k!vo+l!#Wj1k!vh8!#U`%S;7!va&!$L9$O2S;8!vd,!#V-'!v]/o!v]&o!#W?4n!vV5!#U[%!#W/2q!vE6!#7B,VO3S;!$Jk$S;:Q;9!vG2!sB+;eQ;;!#W/>WO3S;<!sT&=!uc&=!uc+>!#W28!%AK';?O2S;@!s\$?!s\+A!%AK'@!%AK/;BQ59Q!|6$!s5$CfAQ60O1S;DQ:}f5!s[&F!s[1EQ5~fG!sO&F!#X,$!#?@D!s%%!#Ru$!#U-'!#Sk'!#T#%}O2S;G!#UK2!#T0/!#U]&!s/&;!#Tp$;HO!$^3,!#Up2:7!sL&I!#W#3!tF$20O2S;JO3S;K!sH3:;O3S;L!s='x!tY4!u0%yO2S;M!sC'!#Xp&:1Q6<O3S;N!tm/!#V%'S;O!v0&;O!#V#-S;P!#V&I;O2S;Q!#T{/<!#V&5:?!#Ux/;R!#Ux?<O2S;Sf8!#Ux<!s{%Bf6!s=,!#V$F!#SHD!#QmCQ!#PMD!#O%D!#N0E!#K@8!#Jc9>O6S;T!#W=GnQ4DO1S;UO2S;VQ6V!$}:%3tO2!#S&+;!#Oy`!#N,'!#V0%5O2S;X!$}J$;V!#Kx&;!#O@C!#PYD!#P+b!tw%GQ6b!tl&!%Fk&!tGDZ!x1q?O6!tyBYQ6`Q!%E',!#PCI!uX%]!%%j&g02gX!s?$!%F?$dO2Q19!#ZX,O8O8S;Z!#PR0S;[!#PY\pB013!#Oh$2!s+$3!s+$4p!#P0%95__x1!sG%9i3:!s5$!sP%:!s+$6i3;4__p!s:%;!#8=M!#PL6<O2S;\f8!#P+,;]!sP2;\f:!sF/^Q:eQ!#Ok'4Q1[f7Q!%Av-6O2S;!&C&$3S;`Q1DfAQ1Tf>!|g%!$Hs%f:f<O2!$^8$!sp$?!#PI$;a!#PI%<!sP+!$\Y$!sQ-=!s<$f?!t0%bQ1DfHQ1Wf=!%Cr%!#H~%:j!%'w$!#FE+!s+/S;c!s;5!s+J!#Pl`9!s+$:!#Px$!s+$;S;d!$]|&p+02XO2Q3s!#Q+2`O3S;!#sv%;f!#E0'22!#Dh&!&8?+!#?t&!sB-WQ!sb+g!$Lu$!sF&O1!s@$!sU,7p+02j!t@%2!t]$!#Ml%f!sD1hO2f>fDfL!%E]%p!$|}&Qp!${b&Vp!$`{&!sX$POJ!|4$ai3<!%Ar$6pB213<!#Og$!s+$d!#P#,q!s8-!#Qb-!#O_,ap+02_!#O_']O1O2!xe,!#Qj~B!u%'3<i3=!uE%7!s6$=!s+$!s2%8O4Q:y!%0k&93O2S;h!$-x+!$5u$;iO6S;j!#R?0q!ua&!#R?,DO2S;kQ28g02h;S;l!$-];N!$-]%@!$6>;@!$>C21O1O2S;mQ:t!|Q%:uQ;kO!$4@&K!&-{+9;Q!%Il02;!#Ay$nO2S;o!sL$!u4$;m!&09,!#TC%;p!}W+;p!#Sp$;q!t7/PQ1q!$-m%!uz+;kQ4`O2!xh&;k!tN3<!tN%r!#UW1;s!t:,s!t:&t!t:'+01nQ1!$0z&!&-=$S;u!&-@-2E!t73=!t7%vO2S;w!&-C12!&-C02Pp+02FO2S;x!sm3>!sm%y!#4p$z!$4g%Q!$4g/GO3S;{!su,Qf1!uU+M!{M%=O4S;|!%6@1f3!tK+SO3!ta$!sg%!%/;/S;}!%/y1f4!t4$p!#}c$!%/s+2T!s^1~!%Jb2iQ24f5p+02Rp!#}V$!%#i+2!'YE$<0!sf&MS<1!{A3Up!$?/%<2!xT/<!%Pj22CO2S<3O2S<4O2S<5!v'&Q!xZ$<6!xZ+<6!xZ%<7Q<2O2O2i3>3HmcpB113>i3?3Hpw!s3$?i3@5Hcon!sB%@i3A2WI!s2$A!t~$!&1P&<8!xX0OQ;w!tw%9<Q;v!x5$<9!x5&P!x50FO3!y%-!yn&FQ!xj$!x='L!x=,<:!x=2!sX&H!v'3@!yY$<;O2S<<p!$=O&R!x`0R!x$0<=!x`2!t%&I!t%3AO2S<>O2S<?O2S<!$/2$p!yf-!y-%!yf1<A!y-7!t1&J!t13BO2S<!s'$!xC$Dp!z93!yT%!z9/MS<E!&5FE2V!z0%F!|=$!&4i+S<G!&4l92Wf!&4l02R!$D1$!sE'!tX'1!tZ/H!x\&!%=6/2MO3S<I!x_,W!uw&M!uw3E!x,%J!xt&!&4p$!xq&K!|03Xp+02NO2S<L!|00L!s|3F!s|%!$F\$f!$,s$<N!|#,N!|#&OQ<L!#6o$!{P+T!s+$!&5I&<P!v}5<0!&5=$!&4y+S<Q!vr5<F!&4|-!}T$1S<R!vm+Vp!yR&!tk$S!sr,T!vp&V!vp0LO3S<!#hk,V!vp&!ur4D!ur%V!s,%W!vG%!vo%XQ4]!vr3!xD$MO2S<Y!sQ$S<Z!vu'YQ<JO2S<[!s?&\O2S<!#gE&<\!vb&^Q<YO2S<_O2S<`!t,,<Y!%^8$<a!s4$[!s4&bO2S<c!sJ'b!#gq$<d!sk&eO2Q9NQ<]Q<_Q<cQ<e!#h,@<ZQ<a!#h,b<YQ<Y!#gi%!tU%f!&3?$Q4zOBS<gQ<\!ty$!t5b!u|$!t5&[O2S<h!t50i!&0qB<^Q<d!tTd!uA$<i!#jb,S<j!uz&<fO<O6!$DA2!~'$kQ2RfNO3S<l!$DA;!sE$!#dE%<nO2S<o!#K'%<p!$DA8!#f#'<q!sy'!#fW'!$DA6d!sV+rO2S<s!#L8/<t!#jm+c!sO+u!#jp2d!#jp7!t$'O2Q<r!#OO,<v!#js+!tL,w!#jv8e!sG+xO2Q1WQ<x!#cx&<y!sw'z!#j|+!sV,{!$DP8f!sG+|!#4l$<|!#gZ/S<}!#k<+!sS,~!#k?5g!#Lq&!#gn+S=!#k?,!sF'S=1!sd,9s!sD&h!#k0+S=2!#k3/!$>t'=3eS=4Q=3Q5BQ!#gX&=5!$DC8XO3S=6!wO0=6!wH'2W!s3'S=!#}j-=8Q5H!sA,9!$DF>YO3S=:!sP&;!wU%=!%4N$!v\+=<Q5MQ!sL+=!$DI>ZO3S=!&}0%=?!wT%=?!wT1=@Q5RQ!sL+A!vg,:m!w>0BQ5U!#{I'=C!#l4;\O3S=!%-c%=D!sf,E!wH&!sB&S=FeS=GQ=F!#l7>]O3S=H!sW&I!v0&I!v0&S=J!#l772!'=M&S=!&8/%=!&8/&S=L!$DF6!#Z$/!#j|+=!#iy,=Q6;!#hA'!#h5+S=M!#h38EQ1@f3O2S=Nf2!#fv,1!#gh,=O!$=lC!$3'D!%~/'S=P!$2%}!&%v'=!#a4;5O6S=RO7S=!#h++!$:yW!$2;'kO3S=T!%~u3U!$7y6!}T$UO3O3S=V!sa&W!#d6&!u$:6O6S=X!#ag$!#aMP3!$2r$!#`U36z!zN+f2O2f4O2S=Y!#?I'f2!#?:$=!#@@%f!#M@/!yF%[!zg%\!sP&]!'}s$!#]^D!#]$&!%9-'!#Yc-mp!$,S%=^Q!#B\1!t>$O2S=!&O@%=`!#@p$=aQ=^!|N$!sL$Q6hO2S=!$T$%25O1!s=%=^p+01Yp+02SO!%wv$!$-3C!#CV0g!~H%2S=c!tP&d!u2&=c!t{3U!t{'e!sQ&f!#GI'=f!u-&gQ=cO!%fb~!%fb,<`e!xw$A!y1$!%fh+2P!#S^$!uW$6f3O!$8h$>!s+$?!s+$@!s_-!$dl$p+024frf2fpflfkO;!sB$!%y_02!%y_$S=h!#X=%;wQ<8Q<9Q<:Q<=Q<AQ!#N'+3Q!#J+:3O2Q!%yR+S=i!#J+83Q<RO3Q!#Ib,=j!#Ib'!#IR$<WQ7;!#H~&=k!#H~+!#Hd$<[!sE$S=lO2S=m!wr'l!#HY$=n!#F=$=oO2S=p!s`'!#HN&7!xQ$qO2S=r!s`'q!xT&s!s`&t!#HN$=mQ=oQ=rQ=t!#HNF<gQ=l!ss$!#GHf<h!%y3%7JOBS=u!#G=B=nQ=s!tIc!u6%=u!#G=-=v!#G=0<lQ!#FF1<qQ<tQ<uQ<vQ<wQ<zQ<{Q<}Q<~Q=0Q=1Q=2Q!#AH$=5Q=8Q=9Q=<Q==Q=@Q=AQ=BQ=CQ=EQ!#=Q'!#<s$!#<FE!#;p,!#;?D!#:jD!#9[a!#9M-=VQ7LO3S=w!#8~&!#8cs!#8R'!#8H$=\!{B&x!#8+^=_!sl&y!{z&z!#7X$!#7Km!#71$=e!t7&{!#6l+{!tB&|!#6l~!#6l1=p!#6l~!#6l+!%w%9!#:V'9;Q28Q;lQ9!'nO$2Q1[Q;o!$p0/=}!vJ,}!#5D%~Q9;!vJ$Q91fpO6Q;hQ;iO6O:Q48Q9=Q9!$pT$YQ3w!#_t,p+02OQ99O2!s;+!${k-O!${k/Pp!#\`$!#c#-O!${k,!&m1$3S>0!y\&;!%0&%!'%J$2O2S>1O2S>2f0O4i3B1l!vY$B!tb$>Q6uQ1>g02icS>3Q9!#iK%2p!%$b,O!s:&O1!s7'Q98O2n!vr%0020!vl$>!u<&>0Q>!#am&Pf0O2S>4!$x}%Wg02kKf!{+$=!%M=+@!s8'3S>5Q2YQ>5O!%M\,@f!t]$>O3S>6!sE$6!vQ2P!vQ0Q!tr$!#ki0!vQ/LO1O1S>7!#g6$!s]1GO2!v]/3O2S>8O!uE'Q!vM%Q>3!#^:%G!sh$\Q>8O2S>9O2S>:!tL&p!#r[$s!t`/!v`+QQ>:!v`3O2!%S_+!#mQ$?O3S>;!#rM$p+02!#4/$!%&10S!uq0Tp+02R!uq+P!zy$><!ut/O!ut%!w3$>!uw0!sc$JO2S>?!uz$S>@!%-a-T!us3J!%&;$>A!tC&!uO%!uW%!tW'S>BO1S>C!s='Q>A!un7i3C3Hk'pB113Ci3D2k!%?d$!'{A+!uv$!#F='@!'wC&8_!%R7$2QQ1!%%?&!uM%>@!x2%p!#i[%>DO2S>E!uC4!%E,$RO2Q!tt,f0!ts7!{%$2Q3wQ6uQ6vQ6u!t?,!t#3f0Q>CQ>B!sl:u!#wj+!wB%Sp+02IO2S>FQ<?O2S>G!sF$E!#?'&!s%$>?!#GM$>HQ<B!xT3I!#x1-!s:&JO!$~J$PQ!%$s1O!#vd$>K!s903O3S>LO!%$s3O!%$s&>M!s>47!s>$NO2S>OQ9NQ>KQ>LQ>MQ>N!%#/EO!sp-!%#}-O!u6%P!%#}P!st/>P!%#}224O4S>QQ>O!$Mn%P!%#x1!vS&R!#b]2KO3S>SQ2RfLO3S>T!#b];!sE$!&hw%>V!#Z3'>W!#bZ8!$zu'>X!sv'!s>'!#bZ-;5!#?80S>Y!#bE+!$KT'>Z!#bE2b!#bE7!#cw&O2!t#$!#Zp'>[!#bE+!#dC'>\!#bE8!#cc'>]!#Z1$>]!s{&!st'^!#bB+!sS,_!#]u/<r!#<A$<r!#]Z0>`!#b0+!#cw'>a!#b05e!#b05>b!#b0+!#cd'>c!sd,<|!sD&f!#b0,>d!#b0/!#cO'>eeS>fQ>eQ5B!$Kx&S>g!w1,;9!w&0!$K[%O2Q;!$6k->hQ5H!$Kx'>iQ5JQ;!+Zg%S>jQ5M!#c5'>k!vC0=!'8U%=7!vC2lQ5R!#bg'>m!v<0!#b-%!v50nQ5U!#bG'>o!sV,=?Q=>!sN,p!#`g&!#az%>qeS>rQ>q!#`g/:p!xf%:p!uf&S>s!$M]8n!vi+t!yA&t!sY+u!&D<=!#_z%!#_u2!#>N$O2S>vf1Q=N!$GG-!#\tE!#J?$TQ=UO3S>wQ6YO3!$jk+=V!$mb$!$Ae&!#JLJ!u+,!#7W0f0Q4C!#?3$4Gf1O2S>xO2!%d&&!'8Z,>xO2S>y!sB%!#TK%!#JR/!#8#'g!#Iz$Y!#9-%kp+02aO2S>zO!&Rr$!#J#C!#9I0:q!tq-p+02SO2S>{!#9S'a!#G6&!sR%!t}&{O2S>|!sK1O3!$7K~!$7K+!$75%!#<#-QO2S>}fv!'E\'!#;x+F!uU%<>!t{+O!uH'>}!#9c0~O3Q8_Q1@Q>IQ1@!#BE/TQ26!&%$$!#A~&PO1O1S?0!#Dt'<!#Dh-p!$/L%?1O2S?!$0R'p+02R!#?L%U!w4'?3!v]$!#>X$P!tQ$!$%O2TQ>BO2S?4!tH$!#}j+!#CS$?5O3S?6!#Jl7!+3J&!tr+!v,%3!v,+!+3W&!u@$?2f0!tW%3Bg02kk!%A-%SQ>EQ!tL0!#<y$!s7&lQ>!+^w0Q?!+a`0!ui&V!t`$!t=$!sB4Wp!#aF%!sB6X!sc$!sB9Y!sc$!sB9Z!sc$!sB9[!sc$!sB9\!sc$!sB9]p!#e;%!sB6!xe$\!sB9!$kR&!sB7`!sc$!sB9!$AN&!sB7b!sc$!sB9c!sc$!sB9d!sc$!sB9!$nV&!sB7f!sc$!sB9g!sc$!sB9h!sc$!sB9!{F$g!sB9!$Et&!sB7!{f$i!sB1m!sB&l!sc$!sB%!sV'!{-$kO2O!+_d$!+eC-!s7$!+e<-!s7$!+e5-!s7$!+e--!s7$!+e#-!s7$!+dx-!s7$:!'Bb+!+c3$;!s7,:!s7$<!s7,;!s7$!+d\-!s7$!+dU-!s7$!+dN-!s7$!+dG-!s7$!+dA-!s7$!+d;-!s7$!+d5-!s7$!+d/-!s7$!+d%-!s7$!+c{-!s7$!+cu-!s7$!+co-!s7$!+ci-!s7$!+cc-!s7$!+c^-!s7$!'F42S?7Q?5!#j;%<D!#OL'p+02TQ!#6X+!xT&Uf!&K/$!#6K$O!$-k&CO2!#8h,\Q>DO2Q<C!#8?'!s<%?1O2!#8G'!s|%1!#R~,Vp!$tI$S?8!#881!'y_%!$5l$!tX&!$55'!t`&!#8/'f:p+02C!#NP2Q!#NP$?9!s903O3S?:O!#NP3Q!#NP&?;!s>47!s>$<O2S?=Q9NQ?9Q?:Q?;Q?!#MZFQ!sp-!#NP-!$B{$?>!#NPP!st/?>!#NP36O4Q?=!#NM%RO!#NM0RO1O2!#ij~!#ijCQ!#E^6EQ1@f1O2!#~'C!#}4\U!#}4&??!sVBU!$_#1S?@!#jf'?@!#ihB!x%$DQ1VQ1Wf0!$Yk'DQ!+[O&!&vq%?A!#iB-!#Y$$[p!#@M$!sv$!&`#H!#Zd$UO!#Zd&U!t-&!#Df~!#Df4!tZ/C!tZ+C!#\@%eO2Q<4f0O!&v7$pp!$L|&9!zp%7!#@y$3}!%YT$mVQ?7!#T]$YO;!#`$4>IO1Q>=O3Q>EQ?6O4e!#CX+C!#^q$6!sx$O6Q><!tE,Q>3p!#ao&QO2g02o9!s2%1O6Q!$I@$8O!#n_$Cf4f0f3!&ak%~!#E}$YQ>;O1g0310S?BQ6u!#`F+!$KH/!+[q$S?CO2S?Dp+02PO2S?Eg031LS?F!#6x&<!$L<%!so/!$K6/f5!so%GO2S?Hf0O2Q?F!#\m%O!#^s/!'$Q%31lS?If0g032JS?!%iF$!#YC,IO3S?KQ!sw%LQ1[Q?K!#^Z$?M!zf$!t,+uQ!#N;%D!tp&?J!%]`$!sI$!'E@'f2f1O3O1S?N!{5%!s@,1f0!'~L$!se'2!~@$!t0%1000S?OQ?N!sF,3f2!sF0g032g!tC%f0!#n-'0012!s-%!#x:$!%_9&?P!u$&?O!|a$V!s+$RS?Qf0Q?LQ?MQ!#]>2>RQ>TQ!#\81>XQ>YQ>ZQ>[Q>\Q>^Q>_Q>`Q>aQ>bQ>cQ>dQ!#Wd$>gQ>hQ>iQ>jQ>kQ>lQ>mQ>nQ>oQ>pQ!#U6'!#Ts$!#TF?1!$5i&64Q6>Q!';>7<!$x[,!%PT$?R!sP&!%N8B!$5d$f2Q6FO4!#U83!$nv9!%L?V!%GW$!%?y&O6S?S!$qOM!tAW=V!%E^,UQ:VO3S?T!tO+!$nKV!w]0!{1'2O3Q!%>j'?U!$kM%4O2S?V!#>k%=\!$3t$!~U%W!sW-!s+2!$j?7f!#cG%23!#W3%fM!}p0aO3S?X!&Az$W!#5$%!#8pB!'Ou'1[Q:l!#3_/G!#Av$!s@&>|O2O3O1!#9'~!#9'3!#YR%p!~_'IQ6vQ!#4a4HO3S?Y!vt&ZQ1[Q?YQ<;O2S?[!#4a'eg033HS?\!$R|/!sa$]Q?]O2g033eS?^Q?]!&`f&!tB%!sY-g034GS?_!s4%Q?]Q?ZO4S?`O3!sJ+Q!sE0[O4S?aO3O2Q?J!u++Q!sX%!s4+!sG$!tw'!#8>+?DQ<<!s='p!#z5&7!&t$$!tm%FQ?E!#Gv$!s4%!#p+-!#qE,f6O2S?bO2S?c!#pA6!#Gc$T!$\]-1\Q?!+5c&?d!#p`;!%q['!'_o$[Q>F!%uN%?O2S?!#<g&S!t1&S!#:c'2!'dd&?fQ>~!#[$+N!#KF$gf8f5!#76~!#76]!#dS8>v!$E--!#E~Y!#EQIX!#EQ,h!#EQ+h!#4zHQ!#=O+!#EZ$f1!#EY1f!wa$!#4>4f0Q1XfMfL!#c}J!$Be&GO2Q1WfG!#Cv&!sF$!#3M~!#3M-2!y^~!y^X!%#^J!%8r1!%6z+!#=~&;GO3S?i!%79+!%gW&S?j!%9R/:6O3S?k!#>l+!%g1'!%fp121O2S?lQ!%fI4?m!t^&!s/+9tQ!t5%!t#A?l!t0'!%gZ&;GO3!s:39w!s:+9yQ9{!%8s5!#A&'?m!#@a-O!%gwF:?f;!$Oh,;!%gm6!%7r&!%8=-!%8{,!%8x4EQ1@f7O2S?n!%8f-S?o!%8i'!s+%;Q!t@0!%8{Q!#AO:!%d{I!%fz@:J!#m]$S?pQ!%fd0?q!$R%C!tgb!%fY=2!tg&S?rO3S?sQ!%fS0?t!#DeC!#E/D!#D|U:N!#F?1!$UD|:N!$S?A=O6S?u!%8oE!%g>C!%>ff!%;hf!%:i\[Q;T!v$-!%ba$!s$7!%9/v!s+$!$@|$!$ES9!s%;!%8d6;O2S?v!%b2/?w!sP2?v!%b2/?xQ:e!sF&;f5!#Jw,!#<p+<O2S?y!%7m$!s7$:!#et&f<!%8J$?z!s6&7Q1[f:!#J+/9!#6~$O3Q!%8p'=O2Q;!+$k'!s6$S?{!#>$$!$$<$j!%8G6!s+\!%8Df!$I6,Wp+02Y!%b>$1WfMQ1X!%bH$?X!$%p$?|!%82+3!$&,%fM!$cg+!s:'Q2W!sZ,}!s1$!sF+>z!t4%!$#+'!$##-iO2!%az%IfLfbf`p!'8B&Sp!&yt&!$xR%I!zc$!%a~K:r!#~a/!#`y~!#`y5!%a^4><!%a@+?~Q!%a,6>~!$Hm$@0!%]I$@1!s?-jO2S@2!%a,E@0Q@2!$U&b>~Q>~!#kL%>~!%a,6:{O<!#E&N:|Q:~Q;0Q;2!#j`|;BQ;CQ!%WV,;EQ5~Q!%W>R!%Sw??n!%S[-S@3!#As1;Qf9!sF/!#Av@:@!#Al/@5!#Al2S!&'u/!#Al1S@6!#AoB!#@PD!#?-,!%Jw|p!#8n+!%Je%!s+$;Q!%EM0^!%EM7fO3S@!'-,%!#4>'!+s8'!%EJ5!sB,WQ!s_'!%EG'8O1O1!s=$!sR,7p+030!t:%2!tW$!#3D%l!sD1n!%EG'!'=f$p!%E8&Wp!'/X&\p!&zU%2!sX$V!%EG&p!%E=a!$$u&!tg&!+^]$!%E=~!%E=6p!%E36@1!%E3&?gO2S@8!%E3+!#Wp$@9O6!%E08?c!$Wg%!#Z/&?dO!,]m$2S@:Q>!%NA%?~Q?cO!%D62!$K0%!sr$@:Q>J!#<e%[Q>JQ4=O2!s[/PQ1q!$IY%!tL+1[Q>HQ;_O2S@;Q28!,`q:!&bE$!s$0S@<O1S@!+Cd%!$LP$<C!$LH1@!+PK&[Q@>!t`%@!%yT$!&jP$!#|]&P!+K?32KQ<4O2S@?!%Ch2V!%::$[Q?8Q<VO2O3!%8T'!%8D/!%C1,SO!%8#&!%C-7Vp!$~1$!%=L,Y!%<F-!%C'7Wp!$}n$!%<{,Z!s[0!%C$;Xp!%z]$!%<R,[f0O2S@@!sc&M!wh0!uI+[p!$;w%@A!$@'-!%G6$@BQ!wS-@AQ!$qf1I!sL%!wh,W!wh%D!wh,D!wh&B!#[>%13>!s+$?!s+$@!s+$!%Bq0@E!wa0UQ@?O2Q<5O3S@F!$n]4!$#C-4=O4S@G!%BH8NQ<!$]`%!%T:%!wb/X!w,/S@H!%B08O!uw3!#iB%p!x_3!x&%!x_0S@I!%B#=P!t$3H!t$,!y+0!xJ%!y+/MS@J!%AvF\!x~%K!%Av1!%As:]f!%As1!,GM%!sE'!tU'!%As,!wc&]!#j$/S!%GN-]!ue&S!ue3K!y`%LO2O!%Am1!zu9^p!$>y$S@M!zu/!%Gc$@N!zu0!%C&3!t4$O!%B%,@O!zo,O!zo&NO!%A~>@!$vx5@@!%A~2!vz5@K!%A{/W!#5L$Q!vu+\p!yN&!te$R!vx2!#mz0RO3S@S!v2,\!v{&R!uf3J!v4%T!s,%U!%Ax+!%Au/!v}/!xL$SO2S@V!v}/!%p`$@W!v}$S@X!w$'VQ@LO2S@!%BP%@ZO2S@[!vp'Z!#HO%\Q@WO2S@]O2S@^!tG,@W!+'J$@_!s4$!%BE%@!sp$a!sJ'!%$E%@b!sk&c!$xg$@[Q@]Q@aQ@c!#I7AXQ@_!#I7b@WQ@W!#I7%!tU%dQ@=Q4G!'rvQ@<Q4G!sn&4GO2O<OBS@eQ@Z!u_$!tsbYQ@!%D+&@YO2S@!%D+/@g!$z^B@\Q@!%DKc!uA%@g!#LR-!v]%@d!%Br&9mQ2RfTO3S@h!$]v+9o!$W|'@i!$^h8!%=8'@j!s[&!s>+!$^h$;@!#U:-S@k!$^`+i!sb+l!$^`2jO!$^`6!%~7&O2Q;?!#Xj,@m!$^`+!%~['@n!$^`8k!sG+oO2Q1WQ@o!s{&!st'p!$^`+!sS,q!%A|8l!sG+!$^r%@!$^r1@s!$^r+!sS,t!%=U,n!$[T-@u!$^c+!&:5'@v!sU,>t!sD&n!$^c,@w!$^c/!$Zx'@xeS@yQ@xQ5BQ!%=6&@z!%Am8^O3S@{!w=0@{!w6'2W!s3'S@|!wA/}Q5H!sA,~!%Am>_O3SA0!sP%A1!wC%A1!wC1A2Q5MQ!sL+3!w<0;!+Iw%;!+Iw1A4Q5R!%kC'A5!vL,?|!v{/A6Q5U!#Zg'A7!%AR;bO3SA8!sM&9QA8!si,:!w0&!sE+;eSA<QA!&-f?c!'Gh%SA!&-c%A!&-c'A!&-c826!x2'A!,qo$QA!&-`'A@!$2dF!%AO4:1!#pu%SAA!#pv'9tQ6AQ!s7%!&&r,AB!#{A7!#Th$F!+Eq/ACO4SAD!#TWC!&R$d`Q!+BJ+AE!#g0+!%@J[>wQ6mO3SAF!%,{+?T!%?{$A!&S;&!soGAG!'}}'>!%-[&!%-XV!$3?1?UQ?V!#>V/=ZQ=[O2SAH!#=@$AIQ1[Q?W!#=@$A!#P1+AJ!#SC$AHO2O!%-vE!$3C,;!$3C$afU!#Uq%3p!#cQ%Qp+01_O6SAK!u<$!%?#K!u3&^!#@Q-O!{3%L!u?&MQ=`!u4%=aQALO!%-i~!%-i,@^!%-i9V!#O5$=p+02<!%-iH!s'$:fxf8fvfrfq!%>W8P!+98-@?Q@EQ@FQ@GQ@HQ@IQ!#Ja+3Q!#FZ:!%>T0!#FZ83Q@QO3Q!#F85!#F$$@U!%>N+!#ET+!#Dx$@Y!%>K$ANO2SAO!yi'!%cb%AP!#BQ$AQO2SAR!s`'!#Db&7!zH$SO2SAT!s`'S!#Db$AU!s`&V!#Db$AOQAQQATQAV!#DbF@eQAN!ss$!#Bvf@f!%>K-AW!#BkBAPQAU!tIc!u6%AW!#Bk;@hQ!#BJ1@jQ@kQ@lQ@mQ@nQ@pQ@qQ@sQ@tQ@uQ@vQ@wQ!#={$@zQ@}Q@~QA2QA3QA4QA5QA6QA7QA:Q!#:D'!#9i$!#9<B!#8P,!#8'f!#7Va!#7H17LO3SAX!#7HNX!#7H~!{h$!#72'!{h%Y!#72+Y!#72RQ!#6_OAMQ=y!#6:%z!#6:~!#6:1AR!#6:~!#6:+!%=}B?e!#Vd'>G!$sA/AZ!wK,!#R[$Q?eO2SA[O2e!sg0!#e}$?f!#es$Q!s_$!sL%!$tn%@8Q@9O6O:Q>3Q?Hp!#`;$!$Uo+i3E3NEk!uN$Ef0O1i3F1s!u1$13F!u1%12~1112!xJ$3FQ99g034gSA\!u$$p!':S'Q98O4O6Q9:fkQ99O1!$VO&!s+$DQ!'4e->Q8v!'4e%1Q:sQ!&-c:!&'\$8tO2SA]!ue&8vO1O1SA^O2SA_!&,m-A]O!#h]2!&,M-A_Q!&,<&;q!sS/!&,16!t=%8uO1SA`O2Q!&+b&;t!s`'+01nQ!&+G'!&'}$;zQ;|Q;}Q;~Q!&$`-!$v'$!u>%aQ!sw$!&$#&<7QAaO!#cdJAb!%T<92Q1?Q<GQ<HQ!%xw-!%x]$!tG%c!tG&!%xG%<OQAcO!#]<>AdQ<QQ<TQ!%v$1!%t|$!s{%e!s{$SAfQ<\O2SAg!t%$^QA!zp$hO2SAi!vt-e!+zJ$AjQ<bO2SAk!sU$d!sU&l!#<P%gQAhQAkQAl!#:|AfQAj!#:|ceQAe!#X?%!tU%mQA`Q1e!#Z4Q8uQ1!sn'1e!#Z4%An!%sh'!%t}H<j!t_&Am!%Sk~!%Sk~!%SkJ!$5J9=R!$YbC!$ht-SAoO7SAp!#=@B=X!#<`F=WQ!+e91U!&I>%8tO2O3SAq!#<v]!%fW?f4Q1Wf2!$jD&ArQ1qf!&dm$[Q=]!#<|$1[f!#3N&s!#=-H!%U27^!'J:$!}B%t!#L3'!#~-$[O2SAu!#Mn%!%eag!%eD$!u,%v!tD&wQ!%e5&=gQAv!#>=~!#>=/i!%e&~!%e&,!%dr-!#7\;3QAdQ=iQ=jQ!%cd-AfQ=lO2SAx!v>$n!#4F%yO2SAz!sJ'jQ=qO2SA{!sJ$s!sJ&|!#6A%xQAyQA{QA|!#6AFAn!%a$'!%b=H=v!#4U~!#4U~!#4US!#3akw!#3a'!#3Kz!#3:1x!#I8%!#30WAt!#Hn$!~hnAwQ!%`s&=|!~R~!~R4z!%`h~!%`hM>QA^O2Q!%`L&=~Q9>O!%`A7O4O4pB213A!']_+Jp+!'aC%LO3SA}!'Z\-fi!s4-1O6Q27QA}p!%Vl$fm!s/%1O6Q80QA}!$yJ%KQ26Q9EO1Q9A!'as$B!si%4ei3G2PD!us$Gi3H2SL!s2$H!$tC$n2!uQ%000121!$tA,pi3I2H!s^%I!sR?212N!sX$|faf1f5O!wJ$!${p+!,b'$ef0O1!xS'!w+'!s0%n2002!'vx$!w7$1!'ru+!'{5-8f!'tT-!#OB$p!%]c$!u{&>!%]I/?!sM$O2SA~!#NR%;O!%`?1:O1O1SB0!vP%5f^!']Y+012QQ8`!tH$3}!'yv+fO2!u>&!ze%|!sQ$v!s+$w!s+$!,d5$!,JF$!,f,${!v=&Uf0fSfIfEfAf=f9f3O=!s@$!$}0'8MO1g036a!+-z+UO3SB1!+%i/kO3SB2!%cM+HQB1QB2O3SB3Q2YQB3O1SB4!sG/!su+VO3SB5Q8!s-$6!sT$6O1SB7Q1q!$py&!sU-W!$mL,!#rq$3SB8O3SB9O1SB:Q1DQB9!{},!#n3&fWO3SB!+A%%8W!#Rc'8!'Xd$QB;O!$`@$B<O2f0QB9g037A!tP6XO3SB=!tS0nO3SB>O3SB?O1SB@!tS$?!tS6!sb$!+<|%!++',8!#q7$QBA!tQ%BO2SBCQ48QB?QBBf!+9:&BAQ8!si$Df4g037[SB!tj$1@!zW-!+4W::!+/6+!#vy$!'4q&!zw$9Q1Zf!+u9$!$&|+1i!t^%FO!+5-I2O!+M/%!++T&RQ2Hp+01DO!+/b2=f!,]=%!#wH$EO1Q8PO!+/R+8RO2SBGQ1TQ7x!$Bj'1!'de$2Q7~Q1TQ3vp!,f,$!so,!+:P/7O3SBHO2O2!tJ0Bp!%e9&!}Q'B!+Nl&!$,r-!%:l&!$;w&CQ85Q8hQ28!$@L%8iO2O1O4!y<'=fdf:!%&|&!yJ/eO3Q88!ux+37Q89!wD'fgf=O3i3J2E!#S4$Ji3K1E!s1$Ki3L3NEa!s3$L!#SR,Si3M3LR!s?%Mi3N3Sa!sF%Ni3O3Sa!$U/$Oi3P3Sa0!s3$Pi3Q2C!sY%Qi3R3Hr!s3%Ri3S2Eg!s2$S!t,$Xp+01o!yqC!$w\'f1f0O4SBI!z%&!-vC$8b!yw/<Q1Z!sW,2f1O4SB!&Sj2!zT$2SBK!z/J!sw,3f2O4SBL!z?+?!z?1GO2SBM!zB2!sf-4f3O4SBN!zR/H!ya-QBNO3SB!+<^6!sk,5f4O4O3SBP!~9+!sK56f5!sK%!-Tv$!{A,!'q{$!+7E5!sb,7f6!sb%!-6v%!+7L+p!,t\$!u3,L!u3/!sg+8f7O4SBS!$|&%!t9%8y!{o,E!sR,9f8O4SBT!|#53!|#2F!wW6:f9O4SBU!$;i-Fp!%Dp$!#;D%BO1O2SBV!|_,!#;N'A!v&%!|k1g!t+,;f:O4SBW!|{7h!%#?6f<f;O4!$o\$!}:%E!v=6=f<!sK&!#6WMK!+>g,j!zwB!+C{'L!+>W,d!#5s3M!+C{,eO1Q!+Cn%!+CV$!+C>'g!#5b&!+C;&!+xZ%!,3m%!+C;%!v]+7!u^,FfE!u^$!vZ'8!vP7GfF!vP087!vP6HfG!sK-=f:!sA,IfHO4SBX!#vm$3J!#5$$!#4y+2!+ek$w!s+$x!s+$y!s+$z!s+${!s+$|fj!wOCQ!#3~'N!wP-m!#3IJBJ!#3:'O!w[-g!w[4PQBL!w\+h!~z0L!|^$!~w'B!$BQ+BP!~C-fj!~@3!~b'!+BL,l!x2+lO1QBR!x20QBSQBX!{[6QBT!{\8JfI!x20!u%,U!%/s/!sV'KfJ!sV%g038;SBY!{o+O2SBZQBW!sR,Lf:O4!s5/KO4SB[Q8g!t/$Z!$2?%B\QBZQB\f0f;O1i3T2!#UK$3T!~,-O3SB]!sr-O3SB^QBYQB\QB]!s%$^!t#$HQB\!t#'_!sD$_f0f<!#I0$!sy-O2SB`QB`Q3}QB_QB`O2O6!sh+QB`f;fLf1O6O6!s>&@!tu$^f:fKf0!s<$!w9&WQB[O3!#OL$J!s+$K!s+$L!#H7Li3U2z!ul%!#iv$!%C<%i3V1p!#ox%V01012112K12Pfhf^fZfVfRfNfHf2!sU$:!tQ9!#PP'B013M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#l^$X!s+$!sD$2K!#Me'!tX4p!+Z|&^f|fxftfpflf]f\f[f4!s\$=!wB&JQ2YQBDO1SBaeQBa!'t%-fYO3SB!,]L$!$;r4fZO3SBcQ!$;o-Bc!$7C%!|5$!s3'!$9+&Q5H!s;'!$;f0XO2Q1WQ2!#Gw$!#W?&Q5M!-jU&!$?[0e!}_%!-fi$!sU-R!-gE'!%w0/!t~']O3SBd!}q,!s]'UQB!s]32hQ2g!sH,F!-eN'1@Q2m!t#$B!#?U-!v?1O!#F],!$CA1I!$CA+!$Ar'!s:'SBe!vJ1!sE1!$CM8J!sc+f!vc%Bf!vc5!sP0!$CG8K!sn+!$?C%BgQ!'JX8!sP'!%{55!-D5&SBhQ!'JX6L!sa4!tN+!-D#'!s5+!wE0!sJ1!s_/N!tB+i!w^'!x_&p!&6q%Bj!wg3!sG->O3SB!'K-0Bk!wi-!s3+!{'0!'K68!s~/?O3SB!&\l%Bm!wa&m!wa4!sI&!&^T>@O3SB!'z2%B!'K^%B!'K^4B!'K^5!sm/AO3SB!%{S$!{d3p!w[6!s`-BO3SB!'L:%Bq!w]/!s<'!sZ5CO3SB!'{Q$SBsQ1@f5Q5tO!-G$$!%Zl%!v&%f=!s?+:fQ1Wf8!s?'E!sX,TQ1Uf!&5t$f@!wd'9H!#<=1fqO3SBtQ;{!#<$&g038YSBuQBtO1SBvQBuQ;{O1SBwO3SBxQ4p!sa%!sp%O1QBu!s`%O1!s?$HQ!+3b'Buf1!sG$f!+3b+H!+3b&397!+3b7ByQBtQBv!#xS%BvO2Q;{QB!'X^&BwO2O<fIO4QBx!%eH2N!%eH$Bz!s903O3SB{O!%eH3N!%eH&B|!s>47!s>$}O2SB~Q9NQBzQB{QB|QB}!%dREN!sp-!%eH-NO1O2SC0!%eHP!st/C0!%eH33O4QB~!$yc%OO!%eH0OO1O2g039XSC!#]c+ftO3SC2!sR+BuQC!$`=$C!#^0/2KO3SC3!sN03!$TO$!#nd+f1Q60O!,I/61!%?L3!'Nq'!'Pi':1!s8'@Q:!%='+!%?~+!'OT42!sX,6A!%=]+!$Kw'AQ6=!$Kw&C!+Qk$!tUD!,l<':3!s{/!tU>!u8,2Q6@!sX+!t?'!+#vGACf6!${6&C!$zb-SC5!%>{36I!sH/!${80!%J<O!%5v9!'|,JX!%<G;4!#_#$;X!%<<,!$$OC!t\b!'xX,?sQ:N!tIN!%\SW!t>%X!%=:L!st?!%>0%!'yK&!sr`;X!'z?0C6!$RFe6UQ6bO3SC7!&m:/!saHX!sa&8!%og/!,Q5+!%&-`Q!#3r4!%:e'2!#@+'f6O2SC9f3!#?u,!sM1C9f!&A&,!s@'f3!%;-/!s;$6!%:h$C:QC:!#ij'f5Q2R!/j|&!s7$!&<n$!%jZ$!sf%!s+>!%9nCf0f=fKfJf<Q9e!#Hh+zO3SC;fBfPfQf^!#C\$;!v[$ai3W7__sat1!'HO$Wi3X!s7&5!s7$X!s='Y5cstr1!s5$Yi3Z!s5$!'qJ$!wO$!%$X&i3[2E!s>%[p!#y&+fi3\3H1!sf%\i3]2!sr&]i3^2q!s2%^i3_3H1!#w-$_i3`3H13!s3$`i3a3H12!s3$!%+3$\!s~$gi3b2!tV&!#yv$!,nN$!#zx@N!s+$s!s+$!#{+AO4!#?Z$3Kf0O1QB:g03:;QB@QBCf0O3i3c2NE!sH$c!#z1'!$Bi:1qQB4Q1DQB3!#oo5!yG$!&CM$!#Ct-1kO3SC=!yJ'QC!,1<%C!-|o%O2g03:Up+026!#vu%!s'$!+pq$!#vu'5!#vu/!&L?%2SC>!#>;%!-Ga$C?O!#vx,!%''$C@O3fVfUf!}a$!&\}%!&[A%!%rl$fX!&Tz$CA!tB%2SCB!tB%!%_S$8!s=&!&Wg'8QCA!&[I61E!%a@$!sL%9Q1ZfY!}V$\Q>1O2O2SCCO2SCD!#D7%WQ!%u3$CBQ!%tZ'1Zp!'II$!#jd0f!se%EO2SCF!%t|/CCf!%t]11q!xO%Q!%eR6fYO3SCG!#uC/oO3SCH!%e2$1[QBb!tL/!%]Z$O2Q1[Q8Y!tf3g!tf%I!sJ&?FO3f!#]s'HQCGQCHO3SCJO1!%vE%!%e4$!ti'f0!%hX&QQ?C!t4&^QB!'>A$CK!%v$03}!sh%O2!uI0ZO3SC!+X~00O3SCMO2SCNg03<V!t?&CN!%vT/HQ!+Y]11O3SCOO3!0#g&!u@-LQCMO3SCPO!%vh'\Q2LQCOO2SCQ!%vM0=1!sW&2f0O4!$K`%!|p$Q1DQC!$Io,!#Y9&8!$Ri%8ZQB!%gV%!sQ$P!sQ-!#Xm%8\!|\+!+}u&CRQBc!sZ%!xb'CQQ!v]+!#ye%HQ2c!ue02O3SCSO!~,-!#X<&!#Nn-3O3SCT!}x,!-~-$QB!-4O$3wQ!#M},!}O%3SCU!s6$!z?,f0!sJ05O3SCV!z1+2!'Rj/!/Us&SCWQ1!%nc0!s^$X!zD3m!sT%YO2SCZO2SC[!yN/KQ!%}W3!z8%!sM1uQ?PQ?Qf0QCWQCZ!#PQ,iQCV!#eF'BuQ2iO1SC\QBuQCVO1SC]O3SC^!#P??By!sn$\!#M;%C\O2QCVQC]!s7']O2O<f2O4QC^!#OS2<!#OS$C_!s90!w^$`!#OS4<!#OS&Ca!s>47!s>$bO2SCcQ9NQC_QC`QCaQCb!#N]E<!sp-!#OS-!,%`$Cd!#OSP!st/Cd!+^F3aO4QCc!#OS%=!#OS1=!#O%2fbO3SCe!#N~/e!#ON69O3SCf!sN0f!#ON$!&^60:O3SCgQ2Rp+01@O3!&^6;;O3SC!+Wh%CiO2SC!+W['!$~L6!-xy+!ss%!s;'O!'Ag6Q!#]W&Ck!#BA0!t|/fhO3SCl!%$+%!sl03!,@b$!#[R+B!s9'!#^0+3FQ!#]x-!/6^%O2Q3H!#]p0!/7E&!#]p-3NO2SCmQ1WQ3N!t:2M!/5=&!#]X:flO3SC!#]U%C!#]U%C!#]U4C!#]U53!#{v,!sP'U!s<+!sP+3UQ3T!sH,YQ5ZQ!/3w&CpeQCp!#f++WO!#f+8X!#f+7XO!#f+4!s:,O!#f%3!sB'!#f%8Y!xW+qO2Q1WQCq!vl4!sP1!#f%8!+e{'C!%&J%Cr!#f%9!sP'!#f%5!+ej'!#e~6[!s^49\!sA&\!+1F9!+f4'CseQCsQ5BQ>S!w12>U!w&0>!-I3'>V!vl1!s@&!ve3<!+a,%C!&_O%Ct!v^4!sI&!&e]0n!vE%<n!vE4<m!v>5!+dW%SCu!v:29!#m<29gQ9e!v+2!+dU&CveQCvQ5uQ9j!%$h%<sQ1WQ<!+`o&fB!-K4$Cw!#gk7f}O3SC!'Kc$SCy!uh&y!sc'3!+05%I!+05/CzQ5~fJ!+05$C{!-#d6!&4x1!+\J'7!%sZ':1Q?RO!%sR&!#\[2!+/C%9!%%}$::O!st8=!%td4;MO3Q6<!t#+!#\E@!-IB,!#[P$f3Q6I!%raG!$[J9QQAo!%lpE!#V[U!#VM%Y!#VMHc!#V?1!%+=e!+W?'!srD!-'o+!&8/cYQ6n!#]5+6!#XT`Q!ze2?A!#W:+!#3_$!$>w$!s7$!%2c%C|!&&k&W!-A=%SC}Q6!,I_$@Q1[f4Q?GO2!#Wm$!+N|%!&8U9!#WlI!%+J&1j!$Qp$PQ=6f[Q4IfZ!,P]$Np+02HO!-=V$!$Qy$!%Zd$!#UQ$!$Qy/pB213a!&8g/!~[+{O3SC!-C40TO!#Nb'9hQ@CO!&8t$i3d3H!#Xk%di3e3H!#Xg%!t4$3_!s+$`p!#W=3!s+$!%[I~B213!xp$!#Yu0!s+$[!ul,CWQCZ!u@$O!&9z=g!x-$!#JH24O3SD0QBKO!#QQ+eQ?\QCUQCUO2Q?^QC!,qh%ff1O6i3f2PGpB013f!#Y&%!$P`01!$Q42!#Y$%!sD'!$T3/!#T%5!$-H'QB=Q1[QBAQ>yO2O4SD1!&:X7B>Q!$J%$CE!sM%2!&:`3!s`%!s4+2!&:`8CAQCF!&:`-6p+01]!&:`0CB!&:`11E!#Xw'!&RT$7!#X$%:p+028!#X_,:Q1ZfZQ>9O2O2SD3!#Xi1D3!#Tp-1>QCDO2!#Wb$!s}$!$xq-Q8s!#[M%6p!,G9%28O3QCAO2Q!$xS$8!sD,QCAO4O6i3g3Hk!$0\$gi3h2!s2&hg03=R!sU/?QC@fVfUp+01SfT!#N#%B7Q1DQB6!#]m5VO3SD!,q4&!#]m,lO3SD5!#Rs'D!#dK$QD!&P`$D6O2SD7!#NZ$!{5+BuQB5O1SD8QBuQ8VO1SD9O3SD:O1SD;Q1DQD:Q!sb%<O2SD=Q9NQB7QD7QD;QD<g03?USD>QB6QD:!#P~BB5QD8!#Nf%D8O2Q8VQD9!s7'9O2O<SD?O3Q4o!sw$!sz$D6QD?Q4qQD6O1O6O6f0O4SD@QD=!#QL23!#QL$DA!s903O3SDBO!#QL33!#QL&DC!s>47!s>$DO2SDEQ9NQDAQDBQDCQDD!#PVE3!sp-!#QL-!%X<$DF!#QLP!st/DF!#QL3XO4SDGQDEQC1QB>!#PV-B!,:7$!#Qg$5!#Qg15!#QB&CL!#Q2/L!#Q2&8^Q2RfvO3SDH!#Pz;!w6$!'a&$SDJO2SDK!#:9$SDL!#P}8F!#HJ&DMQ!#Q$-F!#Q$9!$3y&!#P}0SDN!sy$kQ2RfK!#Rk9f`O3SDO!#HF1BQ!s9&!$845aO3SDP!#Io/D!$AU$!#Ml$!s3+!#Iw-!s;&!#Iw0vO2SDQQ1WQ2v!tO2M!/nW'!#MH/~!}r%!/kN$!#M60!/l6%!$877dO3SD!#Q27D!#Q222WQ3!',y%DSQ36!#Q=2!sB'TeQDT!#Q=+N!#Q=9O!#Q=7O!#Q=5!s:'SDU!#Q@6O!#Q@?P!sc+V!#Au$DV!vo5!sP0!vv0Ck!#Q-%k!#Q-9Q!#Q-<R!#Q->R!s^4!u%+S!u%+!s8-!#Q@7!sP,XeQDXQ5B!$3n'!w4+Br!w,0B!,0C'Bs!$7P1r!ve9!}f-DO3SD!,eN%DZ!vn&Z!vn4!sI&!#U%29!';T%D[!vr%D[!vr4!sI&!#Q[0W!vd7!s<'!$70:GO3SD!#gu%D]QD\!v_2!sB+^eQD^!%T82?!u['!,;\%D!,;\&!'5-8!#VC&SD`!sV&`!sV&SDaQ!#RT:t!%U9&Db!s\&!-{<&!#RQ$CzQ5~QC{!,4OG1!$1$3!&I7-!s/&!,3c3;MO3SDc!$/H+!,2@%Dd!$/m3G!$/v+9}O3SDe!#Rm-!&Hn4;J!s|'}!#R}&7Q!,1H%DfO!&HP0SDg!u5&Dg!&b6N!&+_&5!s1'B!&G8-!&,3/!&Gd-!sg&6Q@4!&GR~!&GRI;!0;f$3!&GO1Dh!$0P~1!&GOB!td,!&GI/Di!#VUC!,,Vf!v;&pO2SDj!#UHI!&D|~!&D|,!&FTD!&G@D!&Eh]!&Hj/!&Eh:!&Ef~!,$wH1@Q?wQ!&Dq$2;Q;`Q?z!#Wd%:O2Q:hQ?{!#7`$f<Q1[f=f>!z+$1DQ?yfE!#KP%UQ1[f;f<O!$0aF!s+G!&Cug!&Co'G!&Co$CuQ;4!#7~+yO3SDk!#8l+!+rc'2W!#eH'Dl!s1$!sF,7p!':^&!'[v%!%K\&U!sD1WO2f<fBfQfef|p!/nt&Ep!+~f&Up!%,4&?OG!xc$!#Z9H!w4'!t:&Rp!&y4$!$EW+O!%,E&3!se$!#Yj~!#Yj^i3i3PG!$3J$iQ3!,#C<!s'$5!uX+!#Mt%m!&E%+Dn!&E%7C?!%]i$Do!&E%$Dp!s?-jO2SDq!&E%EDoQD!'tPcC?QC!/IS&C?!&E%;!#RL$!#OL$!#O4$4!#O414!#O4'G!#O4/G!s>+M!s>0!+Q`$DHQ!#Ne1DMQDN!&En/50!#LO$fM!#M|$DQ!#Bd&B!#L6+!#J7'|!#J00|!#BS&2~!#Io1!#LA&!#F%0!#Ky%SD!,P/%D!#Fj&!s`'M!#LD+!#Eq,DS!#Ef%S!#Ef3!#LC%!#wQ0!-Ht,!sP'U!s<+!#wQ+@Q3>!#M:2!'SN%DseQDs!#M:+P!#M:9Q!#M:7!#|4'DtO2QCk!#M'6Q!#M'?!#KC&SDuO2SDv!vK$u!vK4!#Kp2!vR/!%,7%DW!#M-9S!#M-<T!#M->T!#M-<U!#6F'!s5'!#M'7!sM'SDweQDwQ5B!#KW+!v}'9!#wE09!#wE'D[!vl19!#wE/9YQ1WQ9!$eR4!#KT'!vA/]!vA&]!vA4!#KC%!v:0!#K9%!v32!s<'!v+/?!+:Q$Q?K!uv2!s?&SDxeQDx!%yT>J!#KA'!#vl%D!#vl&Q5yQ9`!#Kz;v!s_+z!s_&!/Ca&!#wM'H!#wM-Q;CfI!$U|$:}f6!sI&N!sI05~fO!$VG&!,$ye!,$n>!#KQ&:1Q!,$`:!,$R'!,$9'!&p/+!,%^3!#MQ':0Q!,#j:D{!#LI&{!%{v/D|!#LL7!&R\,!,#<$!s1$;Q!&S%-!#LG/!&R?,!+~p$!sW%S!sW3!#LTD!#K8D!#Itf!#HuD!+}4D!+|I~!+|I+!#Ia,!+y#3D}O!&U-~!&U-5!&YdN]Q!+wy$!#H/$3!#xe$?GO2O3SD~Q1Df@Q1Tf=!+wd09f;!0|v&!s^$>Q1UO3Q:iQ;aQ!+vX~!+vXSE0!&X1-L!&X1'!,9$'!#9b&!'l'&!&Wy,<|Q9o!%3[+fO1O1!s_$!sW+@!%jq%!#AS$Z!#HO'!'Zq&f?fEfVp+01Bp!05Y&Ep+01Fp+01Jp!+v#/!'O{%!&WY-=!#FA+!#HZ%!%Nz;p!#Hl+[Q><!&WD1!#HY~!#HYQ=i3j!+v,$!#{=$!t2$!#{[;iO4QDp!&X2&C@O2SE1!&X2+!$Qa$E2!&X2:!#I8%fWO2SE!-V$%Dm!#<]%nQE!1,c+!+u7,2OfNO1QD4O2SE4!s;$!$&U&0!si11[QDmQ4=O2f0!sp+!/}~-!$S|'1lO2SE5Q!$HO1dO2O2SE6O2!t5/!tS&OO1QB;O2SE!0U,%E8Q!'}D,!#KO$E9!tY+E9!%t4$E7!tZ8Of}O1QD5O2SE:!t=,!s{$Q!0#I2p+01e!tk%;!#Li1E!,&z'QE<!t@6!#yN$D7!t-2!tR&~O1!%JS$!s~5!$X;+E=!s~/f0!$Yw$@>SE>p+028!#~`%!v}%!#{]$!ss+!0^-$E?!%;Q53!%;Q&SE@QB=fPp+01UfZfLf0O!$`?+QE?QE@O2Q3vfPO1!td%3mQE!$6_$!wl0!tP$9!y{$!tP+!,h\$EA!tP64!%<{'!t+$Q!t+'!v:%QO1Q8[O2QEA!t63!0:B$BcO2SE!-aw&!vt,p!0AY$!$R@%!x41hO!$+6$!vF'!tj$C!w1,C!w1&B!w1&!uR2!$%&&!sf1D!uR65!uR1!&Yb$!'^h$!sq%;p!-Gu%EE!z=$!t7&!{7+!0\N$EF!t&67!x$,G!t,%TO!#DF&P!zx%!t2-1O2QBFO2SEHf^O6!uI,EH!t9&7!t9%I!t966!u=1S!u=4<!v5$!}h%!%C;$!%Qy/23O3SEJ!uO/9!sj$!%LZ+U!u@%K!'`k'^!u7,!t+$2!x55j!x5%SELf_O6SE!&61&<QCS!uQ$L!vd/QEGO4SEN!u/0=!tl%2SEO!wF/!tx%BK!xR+:!v;%P!v;69!wN,Q!v>%V!wN-!%GZ,EO1QCTO2SERf|!wI/1[QE!&Vy21k!zb0!0_v$ESQEK!t2%U!wJ4!~e$4!wJ/?QCV!uC+CY!ss+;!wB1B0!%G1$!u$5FO1QD0O2SETf}O6SEU!t$&>QC!'fQ&ET!vF4QEQO4SEV!tm0?p!#[y%1!'Mw%Q8d!#6a7n!xB%WO!%$r&Pfb!ta,GO1QCXO2SEXf~O6SE!$/w&A~!t\$X!u_$O3SEZ!%~72!03B%DOO2SE[!#377!%NR-p!$g[$SE\O2QEWO2SE]!u\&!$WJ$E^O2SE_!#3;&^!#]q$E`QE[O2SEaO2SEbQ1qQ!sJ0jO2SEc!sJ&dO2SEeQ9NQE_QEa!s+$dg03B>SEf!s4$_Q3}p-0QE_O2O3!#^V@E`QEc!#^VbE^QE^!#^V%E^!#^V0E[QE!+tf&E[O2O<O6SEgQ9HQ1TQE`Q!08O$!#6G$Ec!s5+SEh!u0D!yd&]!sC/!w4,!sk$i!sB/4jO1SEjO2!uggi!uK'iO!%Gf&!s=$O3eQ4=QE!uv&!0:~%!s,'!sY$!uZ'!$_W%EhQ9H!$g:,r!#5^/7O3SEkO3SElO1!$7s/2rO1SEmQBuQEkO1SEnO3SEoO1SEpQD>QElQEo!$aLCrQEm!uA'mO2QEkQEn!s7'n!ww$3f9O4QEp!$7$2>!$7$$E!s913O3SErO!$7$3>!$7$&Es!s>47!s>$tO2SEu!{A$qQErQEsQEt!$62E>!sp-!$7$->!xr%v!$7$P!st/Ev!$7$3cO4QEu!#fW%?!#fW1?O1!$aN1dO3SEw!#fL-Ew!sK3p!$`U%Ex!sN0x!sN$!$aN1<O3SEy!$aN%B!$5a1!%>M%!#^9+!$796!#c1'!s]&!s;'O!$76,DWO!#r^/Q50!$_f$fV!tA%Cm!s?'B!$_M+!#`|&Cn!|Z$!#`|&!$^~%O2QCo!#`|0!$_@'!#dc0!$_,%SE!#^2%Ez!uM2M!$_P+!#a7,3U!uK%!0l8$!#g~0!$mK%!#g~/!$/o$!#g~2Z!sP2!#_t-pO3SE!/8-%E{!#aD1!s?&SE|eQE|!#h;+!$^p+!#h;0Z!#h;7!$^V&O2QCr!#h86!$^w+JQDa!v0,!sD%[!#gc69!$qh%9\!#gc9\!#gc<]!#gc>]!s^49a!sA&^!#gT9!-EL'E}eQE}Q5B!$^W+!v>'<m!v70!$^H%O2Q<n!v01!$^b'!yV-Dl!yK%D!%EU$!#g\/d!v:6!%J2%9!%J24!-D,'!$53-h!v+7!,lM'!u}+lQ9k!uv2!-C`&E~eQE~Q5uQ;8!$4M/!,'+$WQ<!#q>'!#g<9p!$m%$SF!&dr%F1!s_%F!yQ'!$4>L!$_Z2@Q;HO3SF2!'mI1SF!$2:9F!%;B1?n!,eS-SF!%;E5J!$1vE!%4dE!s+5YQ6gO3SF5!s7'!+z3-!$5x&:MO3SF6Q6qO3SF7Q6VQ?r!%7}f?rQ6VQ!-/#'!sr`!&d9%!-1''F!%;i+!$a<9!'P+99O6SF9!t;A!u{%!u/+!%8F&!#eBi!$-:=!#L;,1[f2f3O2SF:Q?C!%7<$SF;Q4j!%7Y'f7Q6xO2!&T;$f:!se,71f8O2SF<!&>3'3f4O2SF=!~-,!s+2!#dPN6!#T|/Of|!#Ig01EO3SF>O2!~w&!#J<0lO1Q=>O!%no3R!#Ni/`O!$ad$3v!t+%!s;'!sP$Q=>!ss-F>!tR&fSfbp+01P!%9E&!#aY+!$,M/!#b7$!#aU$`!#LK2uO1QCxO2SF?!u58eO1Q9mO2Q@!-']+!0N5$F@!#?$%[QF!0&L$QF?O2O2ei3k3H1!#b\$kp!#dd~!#dd0!$-9Ul3N!%;u%!t%%eO4QEb!su%S!s>$A!s2$p!s21!&fo+!#\a&RO1Q8TO2QED!#Si'!#Z='4>QEF!#Y\,!#YE/!/-C&TQ2UfSO1O1SFAO2SFBQEIO2QEMQ!#V~'!#Vo-2OfV!s^+V!%l5%EP!#VC,!#V1+47QESO2QEUQEVQEYQ!#RG$EbQEeQ!#NJ$!&,+4`O3SFC!#Ez/6O3SFDO3SFE!#KQ1FCO1SFF!s1$DO1SFGO3SFHO1SFIQD>QFEQFH!#KQBFCQFF!#I7%FFO2QFDQF!''@&F!''@$3f8O4QFI!#KQ2=!#KQ$FJ!s903O3SFKO!#KQ3=!#KQ&FL!s>47!s>$MO2SFNQ9NQFJQFKQFLQFM!#J[E=!sp-!#KQ-!15R$FO!#KQP!st/FO!#KQ3bO4QFN!#KQ%>!#KQ1>!#KQ3cO3SFP!#K%-FP!#KQ6:O3SFQ!sN0!#J=%0QCh!#KA%A!#KA1E!$$_$SF!s'$S!#A0&!#KG6P!#KG6P!#KG&Dv!#7R-Q50!%+a$fU!t?/3H!#C/+B!%+H+!%,&'LQ!#Do-!#Kg%O2Q3N!#Do0!#L%'!#Do,!%+8$WQCo!#Do3!#Kv'!#Do,!#Kk$TQEz!#K<4R!#Do4!#KP&!#K<1!#Kf23[Q3Z!#Do1!17c&FTeQF!$ZP,X!#K#9Y!#K#7Y!#K#,q!#K#6!#Kv+!v3/!$7I%C!$7I4!#K]2!$0a-!&S0%D`!#K?9!%'T5^!#K07!#Kh49_!#KK+!#K07!-jI'FUeQFUQ5B!%'C+!#K0'!%j=0<!%j='Ct!#K01!%j5/<oQ1WQ<n!v&4<!-6/5!#KW$TQD!-fH5!%'=3f!#Jx2!#KJ29iQ9h!#Jx2!%7e%FVeQFV!$3N/!-gm$WQ9!#L|&Q5yQ<y!$36;~O3SF!$5s$SF!%tj%F!$6>&!#JuLF!%_2>F!-/e02Q:C!#J7oUQ:NO3SFYQ6VQF6!#H^f!%Xi$!'qB+!srB!#H}D!u>F:]!%Z5$FZ!u>1F9!#Hp~!#Hp4f0f6O2QF;!#Cw&f!#Fi$f7!#H[&!s=%QF!%Rz%F<!22$$!zb%!s+2!#HH[!#Em-kO1Q=:!#G|4Q!#G|/_O1!'[f&!#Ag${O1Q4!'K|%TQ2Uf{O1!#H='_!#H=$QQ=:!t4-4L!s_&fUfkp+01O!#H=^t!#JY,f|O3SF[O2SF!$?D%!u[2dO1Q9kO2Q@!/li'2!#j9$F]!#HJ+!&cp%F\O!$OV'!#HC~!#HCc!s+$l!#H6P!&V$8!sL$!&+t$!%QQ$B<Q!&Km$BB!w?3QO1QBbO2SF^!w28AO1!%Qy$CI!$#f1F_!w2,_!#}z$F^O!#}z$!%R<'2SQ8^!sN+8!t2&!zM%Q8_Q!%Qq$1!17F0!&7d/f0!&7X%!&E@$46O!%Oc%fPQCSf1!/P+'!&8H6CS!&Kj/41!+^Z%!sT9EJ!t90!sL+!t,+f0!&9$%VO2SF!/Qn+0!&ES+EO2SFa!vX%!th0Fa!u2$!t{0!s['FO2SFb!t7/!1:D&XO2SFc!%Tw-!w}%YO1QDPO2SFd!w}8!&M1-p!#p:%Fe!~v41o!~v0!#HZ%!,P}+Ff!xG&d!#=5+f!/pz/FbQF`!uM1BM!u3&WO2SFgO3Q!/Q{$!sC$2H!uu,;!wA$H!/Q{%1I!/Q{1N0!#sb$~!vG,HO2QF!/Qv'!s:&fX!tN%!s5%IfY!%Xf&!s7%JfZ!'9$$2Hf[!tN$!vi1\O1QDRO2SFh!vi4!|L$Cg!#6N42!vV0@!vV%i!vV,i!vV&hO!$3~&NQ8_!t`&KQ!1?w5p!1=D&N!&?r1E!1eR,1O1Q!1eE&TQ!1dt'2!#R|$jO!%`0&!1QR$3O!1SX'Fk!sW$v!2WC$!sr$4O1QCl!u<$!v025O1Q3!{/$l!v055O1QBl!v05!0VV$Fm!v3+E!v3%n!v3,n!v3&l!yc&12vi3m3NK!,;%$m!s9$!&DL$!&DF%i3n3r!/`Z$3n!vQ8KO2SFoQFo!vT2Dfd!vT'!vx%!xS%O!1NC&!$X^&!$At'!1P2%!v_/p!$~3&!1Xc%!&N;&!$~/%!t$%OO1Q3>!ve+!#Sj&D!19m02D!'@G$!w01p!#s{%!w3%p!~$8Q!w6'!vy5q!vy,q!vy&p!vy$+01i!tI,E!'mX4@!x+38!x+%rO2SFs!'mm2K!'f1$[Q9!$,622!%8g$F!1sE$!$-M$LQ!/?v/!'n&,!/lt$28Q9BO1!'n/9Kp+02N!'iK/Nf!'n/B!/F#&f!'i'+Of!'n/GMp+02P!s`&>4!sW&M!wn6XO1QE{O2SFu!wn8XO1Q9WO2Q;y!ug+L!wn%v!wn,v!wn&u!{i'!'0xCFw!wR0JQFs!tK%8|QFrO2O3SFx!wA&K!#WT/AO!&T>,K!xh&AQ!ws$!tp'G!wY'!$6F1F!$9['4SFy!'nH8CQ;n!$lP$!/LD&!w{-M!wF/SFz!'nH8DQ;r!si%!xf0!-={%!si1{!'n67;wp!xo3!'hQ$!xo/MSF|!'4O/!'mr9!1;6$F}!'mrIRf!'mr1!#3J$!'i{&R!tU'1!tW,!wo&RQ?]!wb,R!+W,$!'mF'!wU5M!wU,!zY6[!#Gc-sO3O2SF~!zc8[O1Q?KO2Q<?!t?%!$FX$G0!z`+G0!z`&~!z`+!'796G1!vb5>4!'mODF}!'mO/!,Q'$G2!vR+Q!xg'!te$3!vU2QQ!->p/!y[&GQ!#4C1!%&i%O2SG4!'m<$!vp+>7O2O1SG5!'mL4!v@%!1B|-fr!vj$G!%7v%G7!vm3ZO1Q?YO2!+^L$G8!'mN$G9O2SG!#q=&G!$Lc$SG;QG6O2SG<O2SG=!tI&!sz%G8!'W%$G>O2SG!$r?&G>!$:?$G@!s`&A!'&r$G:QG<QG?QGA!$7o@G7QG7!#eC%G7O2SGBQG9!s~$!$7L`G8QG!%EW&G8O2SGC!'kb-GD!'+'BG;QG@!tTd!uA$GD!$;[-G6QG6!th'!vS$EO<O6!&C}5rO3SGFQ?]O!%r_,GFO1SGGQBuQ?]O1SGHO3SGI!#kfBGFQG!#kU&GGO2Q?]QGH!s7'HO2O<fGO4SGJQGI!#hH/sO3SGKO1SGL!vG$U!tT$!0Ty$GM!#hN2JO3SGNO1SGO!sT-!&B0$GPQ50!%eU$!#>u$3SGQ!+;u850QDkQ2RfeO3SGR!#h|/C!-&i1GSQ5B!s<'SGT!$4:,~!wr$!$4:'!#3x$O2!sl$!s3'!#_v&SGUQ5H!s>'SGV!$4H2F!$D2$SGWO2Q1WQGW!tV2XQ5M!sL,Y!%@&0!'O#%Cy!#b#/SGZQ5RQ!%d~&G[!#h>/F!%<<3SG\Q5U!s?'SG]!sV,F1QF0!sN,^!#b>%!$,>&G_eSG`QG_!#hJ+!'r;'Ga!#hM2!0ss&!#hM0i!#hM+!$s/'!s:,!tJ,b!#h_+!'rc'GcQ5JQ;!,$_%SGd!#hM+!'r2'G!18:0!'qx$TQ@!%qM0SGf!#hS+!'qx'Gg!$4o5!'qH&!v`0h!#hh+!'qh'G!18d,:o!sD&m!'q9,Gj!#hn/!'qr'GkeSGlQGkQ5B!-/z'Gm!vn,=H!vg0!'q\%O2Q=I!vQ/nQ5H!'qy'Go!z:0@!$2z%@!$2z&!s['pQ5M!'qS'G!'tq0!'q8$TQA1!v[2rQ5R!'q8'Gs!un,;!#i6-SGtQ5U!'q''Gu!sN,?}Q?X!sN,v!$ug&!'q-%GweSGxQGw!#iB/A9!u:%A!,Sn&SGy!'p$8!28c&SG!$>@%G!1:/'G{!$5l>O!$v,&G!vN&G!vN'SG}!#iu3Q!#7~5!s%$!&KK2!$t6'!/O2'!-u#-=!$u'=!%CR+!$tz3!&Ko':0!%BF%!$tx1!tU4z!si3!$v^+2!&Mw7!tU,w!sj<!$vQ'67!%ow+:!0XB0!%o|6SG~!#m:=6I!+IK/H0!$8u+!%CS%8Q!/L|$f!+K$9!+eU-!s2/!+J;0:@!sO;O4O4SH1!&Mz~1@Q6Y!&LD,p!&Mg0SH2!#nsC!tLb!&OH,!/N0'7BO2SH3!tW04!$vyCR!#pcZ!%sbP!+ta,H5!#r1_H3!&M\0H6!$<`f!,=T'H!#s'CC!t?Ej!#sM_!#s?$!$@v5U!,^9$6nO3SH8!'zj$H9!wMI!sh$H9!'H''!$>53O!%EiqQ!#6c:!&OD'3!#;d'f8O2SH:!&ON-SH;!sP2H:!+dD/H<!#Kk%C|!2pr$TQ6{f3O2O2SH!#Ug%f8Q1UO3SH>Q!,0U&f9!s9&?!#9C'!0[h$Wf9!'VS&H!$sR/f7!tm%!';4$SHB!#M~'f7!0\K&!%uh':O!#OA$HC!#MJ$H!+H4+H!1/j$QHA!#=%+!s+J!$}oOf!&mu$!#j},iO3SH!&6>&F!1Se&Q5bQ2WQ!s?&p+02aQHE!sD$Op!$fy$f<fHfgfwp!0Ui&gp+02YO?SHF!y+$!%F2I!#Q~224!#lo01MO3SHGO2SH!#A=%H!0,J&!sY0A!':z5!2hE%SHJ!w8&K!w8,K!w8&HO!%G;~!%G;Y!#v]-[O4QG=!'N>9K!#aC$!wi$1!'N>HHp+01ofmflfkfgff!+$=8E!+$=-FsQFwQFxQFyQFzQF{Q!#]++3Q!#YH:!+$=BF}!sd$2O3Q!#X~;G4!+$=$!#XE0!#Vz'7;O2SHLO2SHM!xG'L!#W\$HN!#SM$HOO2SHP!s`4!x~$QO2SHR!s`'Q!#W\$HS!s`&T!#W\$HMQHOQHRQHT!#W\FGBQHL!ss$!#WQfGC!+$=-HU!#WFBHNQH!+%`c!u6%HU!#WF4!#W;%!#Ue$GLQGMQGOQGPQ!#T`:GRQGSQGTQGUQGVQGXQGYQGZQG[QG\QG]QG^Q!#Q6$GaQGbQGcQGdQGeQGfQGgQGhQGiQGjQ!#Mc$GmQGnQGoQGpQGqQGrQGsQGtQGuQGvQ!#J}'!#Jb$!#J5$!#IZN!#F=,!#DTD!#CPD!#BAD!#@~D!#@QD!#?|~!#?|UH8!+',$HV!#?cNV!#?c~!#?cIH;QH<QH=Q!#>Q$H?Q!#>''!#=o$HC!#3=%!'S`+HW!#=O~!#=O+Q!#<CU!#;n$HJ!u'&!'T8+HX!#;B~!#;BrHP!#;B~!#;B+!$3X:!';E&3!1}v$!';E$!';?%f[f1f5fSfKfCfAO;p+01K!'_iX1!'_i&!$104FgO3QEb!yP'012QQF!'^b-!$-N$g!'^b1{!s+'!&8Mh!#C/&E!0}6&[!s4$:QE!%80+!&i&$H!+4r+HY!%4r%4!z%$QE5fuO6QC>fYO6!#ot%6fVO2fFO6QE1QE2!$Q~$GfVfUfTO3O<O!$8o$!u9%L!&lB/0!&lB4!uk$vi3o2_H!sX$!wL$3m!'>;,!uh%!uq2!s+$w!'etB!xq%!sLHy!sLHz!sLH{!sLG3n!sL712R!sL$212~!v@$>!s+$!|/$!'du$3!sj%}Q7[eQ48Q7\Q7]Q1=g03BdSHZ!zK&HZO!'K[&HZQ1!+kk$KQ1MQHZO4Q!3f%-HZO4f1g03DJQ!1?C+H!+ik%g03F2p+01R!0re%Pp!,-]&R!&p+&1Q!&p+-!%HY$!%iA'1!%iA$!0oX,!#z]%f2f1f3g03H!s~$R!s6$nf0!14pT3!'ME&1S!&B-$!1-{5S!'`k+f0!'`h,DQ2]Q1DQ8Q!#PU&[Q8PQ1cQ16O1SH[O!1-t6PQ!s?$1U!si&^Q2aO2SH\!#L2$!s$%!wo$!14pU4!uE+T!uE<T!#S1$!uE,R!uE1BG!uE-RQ!u=:R!u=-!u27g03J3SH]!t@$!xZ&!-Kz/!+~|$R!xZ+!+y&$H^!x]/!-/M$H_O3!']i$!14H'!17;$!16c$!u+%!16^1!u+9!s?'!u+6!w#J7!w#+W!w#%!1355Wf7O!$:m-BH!w#+n!ts'U!s<$!u%,BH!u%&!13-2!s?'!yF+oQ!3&g&!u/&!w&%X!w&&W!w&0Xp+01VO2SH`!w,&T!w,%a!w,/S!|d&8f7!13/28!12_8Z!,>:$[Q!12_2:O3SHb!uf+!#kt,Hb!uf/Hb!uf&!12e2!s?'!uf+xQ!3%-&!wo1!tY'[f;!tY+!12l/;O3SHc!tY'3!,@W+QHc!tY0c!tY&!12r2!s?'!tY'31Q!3#f&!w?-\!w?&[!w?0\!vD$!{C+X!#4w2W!w9&<f;!1&5,!15,'7O1Q!14x+3:!u2,!uU+>O3SH!37k/Hd!t~%!12]3!s?'!u?+;Q!2~C&!vp'3A!t1,8!2UA/8<!s|&!12`3<!s|2BQ!2|q&!v;+`!v;&_!v;0`p+01^!v;+\!v;3[!v;&@f?!v;'!$Cu$;O!$@9$!v,6BO3SHe!v,0e!u/&!12`2!s?'!u/+IQ!2{f&!sP%!13[-8?!sl&!12c3?!sl2OQ!2z?&!us&d!us&c!us0dp+01b!us+`!us3_!us&DfC!15P,8B!uQ/!ul+FO3SHf!tp&W!u^3f!tp2VQ!2xy&!uV-D!sd&^!uV3D!sd2]Q!2w_$!uT&h!uT&g!uT0hp!''x$!uT&d!#3t$g!uW/!0qi$3!'eC$!$[+'8E!}<&TQ2U!3YH%!t_1!uk+JO3!ti2aQ!2vt$g03L1SHhfE!#ek$!sa$3v!2v1$!2vd$3g03Mfp!13['!u1,!s6$jO2SHi!u4&h!u4%j!u2,g!#:/$kfLfK!$t511h!$t5$Hl!s903O3SHmO!$t521h!$t5&Hn!s>47!s>$oO2SHpQ9NQHlQHmQHnQHo!$s?D1h!sp-!$t5,!uD'q!$t5O!st0Hq!$t53MO4SHrQHp!$t8$!$+g$!}P%8!s6&O2SHs!%?q11dO3SHtQ2RfiO3SHu!&PE:1eO!/}w0SHv!$s`4fx!#~s&Hw!sm'!s;$O!2F13z!sP+x!#Tv0SHy!$/A$fy!sI&!$/;-!s^$!$/80!sq+O2QHxO!$p\1!sD+!%}l4f{!tR+!$$q%H!%@34!sM-!&H&2!%,^&!sh$!+84%H{Q!$pt4!sM+!$/A1f}O!$/>3!$/;$!s@,5!}0/!%aj$!t?%|!s5&!s_,!$/>%!sJ-}eQH}Q5B!++:'!vh+!'6E$!vd+!11O%!$2o$!s3+!vh/!s;&!vd08!-\k%8]!vU4!'2t%!vQ3!$_}%SH!&SA%H!&SA4!$`H&!vI/!&WV%!vE2!s<'!vA/!'2x%SI0QC!&}K2!sB+1eQI1!%~%2D!$0Y%I2!uK%I2!v1'!&KE7G!w''I!0/#%I!|-'!0X8Z!$,;,!&J[4|Q!&J=49wQ!&J/B:;Q!&In4I4!t?&I4!$+{/I5!&IqG!$'{%?!,j{E!,j\3:B!,On-SI6!,j_R!,OnO!$&F:!%|]e!&FT~!&FT7!0Gj0SI7O!%|9~!&ECE:cQ:dQ:eQD~!}5%f;!#>G%W!#}^&?zQ?yQ!0De~!0De:SI8f!&D_&2!0Dh'C!3VC%I9QBh!~%,!'le'2W!sI,:!s1$!sF+8w!sq%!#_]$@O1Q8j!,a%%gfkfo!#}-$@p!%zy&j!0CwX>p+02<!#`m':O!&D1+!,a'~!,a'A!#By'mp!%hp$!#?;/I;!&CF+I<!&CF7Hj!#xr$I=!&CF$I>!s?-jO2SI?!&CFEI=QI?!#vicjQH!2c7&Hj!&CF;!#B&2HsQHuQ!#A&1HwQHy!&BY0B!#>o0!#@G,|!#@G4|!#@G,{!#@G3|!#@G<!#>\&SI!'n3$QI!'n4&!#<p+!#?'/!#<t,H!/U^%H|!#@86~!#@88!{C$!#@;:!sC0!#@>0p!$w~%!|m%!s5'!#@A3!sM/SIAeQIAQ5B!#?'+!#@D'!2]j08!2]j'H!&F'1!#?''!vY$DKQ1WQDJ!vB4!#?$'!v>-I!$]8%I0!v>4C!%\p5!#>u%!#@%20!v+5C!#Bb%CX!#?~2!$H@%IBeQIB!#?~2E!&dc%I!-MB$QIC!uk'!#?~-B!2i&%B!$I_$!#?l&!,gpi!&;},!,f%q!&7y~!&7y8Q!&4v07!&4v'!'{2&Dt!&4g,CkQBm!$qq+QO1O1!sP$O!s5&Q8{!sm$!#7X%EO1Q8}!,e3%lfnfofpft!&V4,Ip+01o!,d|a8e!&4C1!,da~!,da=I>!&3U&HkO2SID!&3U'!#TP%IE!&3U%!&0F&FO!#aP,LO3O2SIF!sE$!#uE%f0Q1cQ:JO1SIGO2QI!%4a'QI;!$h~41h!$h~&SIHO2SIIf!&3E2!+|Q62O!3L}$!tX'M!tX%JQ!tB0I<QIJ!st+!/0y$!$`f,LO!+UL0b!#Gl$K!%,D&K!t',SIL!s3$!#iO:!%,Q&1n!+>',!uF$MO!%,[&!%O-/1cO3SIN!1R~'!#jM8I!+C_%1m!s}-GO2SIO!%,u?!t7/d!#k0'n!%-&BIO2SIPO!%-&1fuO2SIQfq!ty1IQQI!+Li&!$|Y-fvO2S!1fI%!t-&!s@'KO2SIS!';l,!#jB0IRQIP!sx7wO!3=s&JO2SIT!%+VGfy!%+S@fxO2QIS!%+P+fxfK!tL%2HfyfL!%+J+fzfM!%+G'NQ2H!u7$012N!${q-1jQ!%/Y1b!#Nm$UO2SIV!${q25f!'9h&!s5%p!#By%!sj2c!sj%!1`?$!$=B$6Q8V!s_,6!${},!$rs'E1!${};!'5e&f!$w$+8!$uW,s!wc%!$yX7!u604QIV!u7/4!uy$O2QIU!tz-5QB!u[/!vH&kQ!uG$!u,'!%&,%!$tz30!$tz-!$yN51mQE;!,o,%p!%4%$!uL-7!uL0!x'%Q!%/v2!|F1B>!%7=%8!#xD,!uj-9!#8K$!#tC-8Y!#mt$TQCRQFjO2QFkQ2xQ!3pT-6O!%[k&!&6P%SIX!3Pu/IYQ!%0B$7O!%0B&7!&/W%O2!{v58O2SIZ!s3&Z!tN$:`i3p3Hrb!w|$p!s+$Mi3q3RBC!s3$qi3r4RBA!+Zn$ri3s3RB0!s3$si3t2N!+MZ$t!s+$O!s+$Q!s+$Ri3u2rapB013u!vZ?8!1n85!4-O%!va-8!#48$!va'RO1Q8X!va'8ZQFAO!%3a0TO!%/}+!3['&!&5\$1!#E~+!%_n$!#CN&!w@,W!w@+!#s/$!3`2/!w:&X!w:+X!&5N%!w:7YO2SI[QI[O3fN!tl,Z!tl&g03OjQ:`f6!#M`&\i3v3HeqpB213!$5#$!$,L$!+Gs$q!s+$r!s+$s!s+$t!s+$!+H,$!+H#%f~f4fzfvfnfffbf^f]f[f8O!$6k92p+01YfWfVfUO9f{!+nYa!#8t4IT!'LP/012QQIP!$5n2IT!$5n03!s++013KQ2YQIKO1SI]eQI]QE>!~#%INQI;QIHQILfGp+01JfOfC!&Ec,IIQ3vfG!x#'!#>C,!xN$!+fA&I;!x-%!#>k&8!&Az,8G!&@[+H!xp+hQ8FO!%:83!+fp/O!#?E$^!#?E$!#SU'o!#=1$!#SU&k!xg%!%F'+I!%F'%I!%F'&!s=+!#A>4j!#5B'!tm$!3eF$!&:h4J!te/P!te%`!te120!|q&SIa!th&l!th%bO2SI!00H&Ib!#U&%dQI`O2SIeO2SIfQ1qQ!sJ0jO2SIg!sJ&hO2SIiQ9NQIcQIe!s+$hQEf!s/$c!&:R%I!#~k$!#Ub@dQIg!#UbbIbQIb!#Ub%Ib!#Ub0I`QI`!sB'`!&:R%Ij!&:R%IdQ3vfJ!xr'Ig!s5+SIk!u0D!wT%Ia!sC/!w/,!sk$lQ!&:BfIbQIl!u;'l!#5I'!s=$!&:B4J!&:B$J!&:B-!-Oy$<f0O4QIk!%m|8QO3SIm!#Dc/gO3SInO3SIoO!%m|0ImO1SIp!s1$nO1SIqO3SIrO1SIsQD>QIoQIr!%%<BImQIp!uN'pO2QInQIq!s7'q!%m|%4O4QIs!#xm2n!#xm$It!s903O3SIuO!#xm3n!#xm&Iv!s>47!s>$wO2SIx!{9$tQIuQIvQIw!#wwEn!sp-!#xm-n!xo%y!#xmP!st/Iy!#xm3SO4QIx!#]f%oO!#xj0o!{,$!%+Z-TO3SIzO!%mT,Iz!sK'B!+E_/B!#3x$50!'Q5$fq!%mi18!%&;0!%mc8!3yw+!#y%%!s;&O!'J<6C!#[n'{O2SI|!#g_-!%%J+BO!#_i4!sd'1!%%G3!sz'O2QI!#_o3!sG/!&x%8!3yV&SI}O!#ZB$}!ul2M!sP2!#yA4p!&OP%!sn%!#uu%I!'J85!sP0!#`55!'N+&!#`57F!s^4I3!sA&G!#_~9!#u?'J0eQJ!w%$E!#_~2F!1Sb0F!#\s&Q2W!s3'SJ1!vw1F!1S_D8O3SJ!#w,$SJ!#ve%J!0~f4!sI&!vr4!sp-9O3SJ!3$1%J!'Y%%J5!v{4!sI&!v<-9!ve2!#m6%!sH,CiQC!%l:2!'|y&J6eQJ6!#`_%FSQ1WQFR!v9'!#`L-D!/0b$QD!&{Z&!#y:I!&7`1:1QF2!#x8%!#x$+!#w{7!$}c$!#we'!sC1C5!+L&/!,rd,!%lKgF5!&6w$J!&3z$H!%lKf:HQ:E!$xI+!srC=Q!t<`!$y_$!0qN'SJ!&7AZ8O6SJ!&7AAJ!&7A8!#dde!#x4:TQ1[QF:!&6w$5!#>u&f6f!yd$!-[<&!'b9$!&7',f6!s:$!&7#&4f5O2SJ:!|q,!s+8!#x8H!&7#2fO1QCnO2!#F9$9E!#Ft$fO1!#4d%TO!%m&&HO1Q9DQCn!s]&fKfPfVfw!%lr/!#wG4!%lr%!#Gf2`O1Q37O2SJ;!tI%BV!#H}'BV!ur%J!/yK$pB!%kj~!%kj%!%kd;!sb%O4QIf!#Nm,Q1TQ3jQI_!#J;$IfQIiQ!#FT$!#C^4PO3SJ<!#C^/fO3SJ=O3SJ>O!#C^0J<O1SJ?!s1$=O1SJ@O3SJAO1SJBQD>QJ>QJA!#C^BJ<QJ!';c&J?O2QJ=QJ!3_u%QJ@!#C^%3O4QJB!#C^2m!#C^$JC!s903O3SJD!#C^4m!#C^&JE!s>47!s>$FO2SJGQ9NQJCQJDQJEQJF!#BhEm!sp-!#C^-mO1O2SJH!#C^P!st/JH!#C^3RO4QJG!#C^%n!#C^1n!#C^3SO3SJI!#CF-JI!sK3p!2JT%JJ!sN0J!#Cn&C=Q2Rfp!#Cn1!'n;%!#Cn@@O!#Cn5@!#Cn9!#CH&SJK!#3F0!#Ck+!#Df'!#Ck1B!#Ck7!sw'O2QJK!#Ck6!#Db+JQ1DQI|Q1WQI{!#?V3!sT%C!#CQ6!#D/$TQI}!#C?9D!#C?<E!#C?>!#Cw4!vG+!#CZ'!s5+!#CN7!'kL'JLeQJLQ5B!#z0'!v]+E\!vV0!#Cn%O2QIC!vO1!#D0'!#CC,J1!#C$%1!vP4!#Cr'!vI-!#CW$TQJ3!#Be42!vB5J4!v;7!#C74:QCg!#Bm2!$1J%JMeQJM!#Bm%CjQ1WQC!1q]&!#|;0!1q{%B!sD'!#BmIF!/#cEC!$;1-!&/j1!#Bn-!/AnF!$x2@!&/a$5!#B<f!%9j%X!,fW%H!2KW$!&/tNJ!&/tj!tO$IG!tO'!uV,J!&/yl!#AN>f0f5O2QF:!#>5&f2!v-$f6O2QC}!#>n+F=!#>_$6~O2f9!#A99!#A3V7p!%hS&IO2SJ!+sv&!#c`$!&/P,eO1Q3!&/P-eO1!#AV'S!#AV'GO1QJNQ3L!sZ&fKfQfvO:!vR$!#ATQ_!%xC%SJO!us%8z!#AT'8z!#AT%O!#AT~!#ATI!#AN2!&,t@213c!ua,IF!uR%Hj!#8:%=QIF!uJ$QIDQIE!$u~&1lfLO2f>O6fxfLfKfJO3O:i3w3LR!ts$3w!z+$oi3x3Sb!z9%x!$uMBi3y3Sb!s3$3!$t`Ci3z2Kb!sR$!$tfCi3{2C!sR%!$tlHp!sxE|2r!sx%|!$u@BO7i3}2H!sT%}i3~2gh!s2$~!sr$uQ7\e!#s5%1!$%{;1Q2M!$tn&2NO3Q2ng03PIQ7gQ7g!$]~%R!$]~/Sp+01Q!#kI'OO!$`T1!4/e%f3!3Z-%3RLg03T4Q7g!%E6$QHhf2!#|y$EQ!#db$!sg$Of2!$]<%U^Q7f!t:$QH^QH_f4f3!#F;2!-iq$SJP!s903O3SJQ!#F;4P!#F;'R!s>4!#F;$SO2SJTQ9NQJPQJQQJRQJS!#EEEP!sp-!#F;-!$r3$JU!#F;P!st/JU!#F;/ftO4SJVQJT!#F;%Q!#F;1!/h}$JW!$\_2LO3Q2RfQO3SJX!#De/HG!#?^/SJY!$\O5!06q'JZ!#E\'f!06n15!&uO1SJ!3v@$!3wo,!$Bw-!06e4f!06b,5W!#EA2!sD+!$Bw5!06%'J\!#B'%\!#B'3!sM-!$\@5!06/'J!&>_%J]!$C-6dO!#E^7f!06P5!$\@%eO!#EX7f!06%'J^!s5&!#EU3!sJ-_eQJ_Q5B!3vF&!vh,5!&rO05!&rO'5!&rO15!&rO+5x!v5,!3uP%!#a<=1YO3SJ!'}|$SJ!2:O%J!2:O4!sI&!v91!sm-ZO3SJb!vE7!s<'!vA0!s`-[O3SJ!+iy$SJdQJc!vI2!sB+eeQJe!'[S=1\O3SJ!3zi%Jg!yB&g!vQ+!3x03!-[2'J!/4T$QJ!#c&$!$\]W!$[/:!s+$I6!20$1!2/a/!'}h7:?!'}h~!'}h7:O!'}P1J!'XtC!tLc!'}P6Dj!'}C3J!%By+!$ZC~0136Q!$X4+1Z!1uv61bO3SJ!&zR%Jl!#3&%s!~h'!yq%!s5/!sR+m!s1$!sC&!#AD$!sv%2!t;%!#83$hO1QHi!$XV%OfSfWf_fg!&M{$R!$XPO8C!$X5~!$X5Q!+Hi$!#?;'!#:i%n!$X5+Jo!$X58!'=b%Jp!$X5$Jq!s?-jO2SJr!$X5EJpQJr!$X5c^QH!'<}&H^!$X5;!#=X2JWQJXQ!#<h1JZQJ[!$X55c!#<<6!1/B4f!1/?,J]!#<<3d!#<<<!0Iu'J!2D<%J!2D<&!#<</e!#<<6J!&O2%J^!#<,6f!#<,9g!#<,;g!#<,9!%|k&!s2&!#<&4!%}4'JteQJtQ5B!#;1+!vV'J`!vR0!#:_%O2QJ!1vY1!#:y'!vJ1!#:V%SJu!vF&!'s^4!#:y'!vB/d!vB&d!#<24c!v>5!#:N%!#;z2f!v66!#41,]O3SJ!ug&Jv!#;w2!44]%JweQJw!#;w27!#x@&!14z%J!14z&!#;g5p!w,+!'pl%J!+hZ'!$XXy!#[i:;S!1n9=!1m|/!'m\2;Q!#<6H!#;2D!#9{,!$YX~!$YXF1_O!/@[51gO3SJ!$|]$!}2&!$~z&!/@X2!s?-WQ!sY'!#X`$xO1O1!s:$!sL&7p!36P%1g!#:H$_!#kF,!sD-o!/@O'TfVfWfXf\fdfhfpp+01W!$Z<aHg!$Z<~!$Z<LJq!$Z<'_O2SJ{!$Z<+!%Bo$J|!'fk72yQJnO2SJ}!~{$oQ!5@I&O!$XW/f4!#n2/JO3O3SJ~!$R1/KQ!$QE1CO2O2SK0O2SK1!$R111V!$R1/!'l9$!,oC%!sj/!1J~$K2O!$P5'1!3er0MO!&Jm+1!/>A,1!'\p$!$As4R!$\3'K3!$RU8!t[%!/>]/1Y!$RUU1UQK1!u[/!|1$KO2QK0!uF-!1N8/1L!uF/!0?~%1LQ!ux$!uQ'R!uQ182!uE%4!$RY:N!vt3FO!su$!tb+!/<]/1X!$Rk21!,6//1NO3SK5!s6$!$]zCYO1O6QIZ!$Q,$403Hr'pB1140i413ridpB0141!sp=QK!3UE&X!$P:,!3Tn$!$]kHOO3SK6!t^0!$Kx7!t$%9O2SK7O!$]n2`O2SK8f\!$]n0K8!uQ%1!$Oh2aO2SK9!t-/!s@';O2SK:!$]n;K9QK7!sx7bO!$]n&:O2SK;!$]nHd!$]nAcO2QK:!$]n,cf;!$]n'df<!$]n,ef=!$]n'>!$]n2!s:'!x5=!wX/V!$bE'`!$Y271ap+01WO!$Y2-5!,|=%TQ1[!#B3'!$Y:0!$Xh9Jv!|I$!ti-IZQIO!wI'14!$X$$M!s+$q!s+$r!s+$sp!$X49pB!$X-A!uc/U!uc+_!{#-!+Gs%!uj-`!v8%!uj'?O1Q5j!uj/!#YA%3WO2Q3\Q!$X/'B!~l$1!#E~,C!#FX-Q3b!v5&E!v5+EO1QJf!v53!th%FO2SK<QK<O3fEQ3fQI\pB!$W=&4!#iC$!$W=Nff1fbf^fVfNfJfFfEfCf5O?ff!$Vqs!{{$!$Vq1K7!$Vq2K;!$Vq0!uI%40f8f3f6!0Bw$!$X~31Sfyf8f7f6!%i@%KQ2YQJ~O1SK=eQK=!$WB%U!xi0KO3QJn!#9z5P!#9z+>f5f4fqf7f3!'vL0JnQK>!$5A$!+D,$J}O!$WR-1QK4!sE%!+lZ$1TQ33Q81!sK+IX!#;_,!zH%!#;b/SK?O2SK!$8R&K!+G^$Q!$bb$O!$W'-K?QK3!t:%!sA$!1`g0!3^>%TQ2U!65T%2QHaO2SKA!#A[&!4o#%KB!sT&O2SKCO2SKDQ1qQ!sN0jO2SKE!sN-!zN$GQ9NQKAQKC!s+$FQEf!s/$A!$VE%KAO!$VECKBQKE!#SrcaQHa!#Sr&a!#Sr0!v$'!s,%!#kY%!u>&O<O6SKH!$VQ%KB!#4U%!w~%KE!s5+SKI!u<D!#We$H`Q!$VQ3!5'I&KJ!$VQgHaQKJ!u?&KJ!#3k'!s=$!$VQ4!uk$v!ur-!uJ'!$VQ%KI!$9q-f9QK6O3SKKO!$9S/f9!$8x$K6O1SKLO3SKMO1SKNQD>QKKQKM!$9OAf9!sl'!tT%!s3%O2QK6QKL!uD'L!$V6,KN!#rA2V!#rA$KO!s903O3SKPO!#rA3V!#rA&KQ!s>47!s>$RO2SKS!{&$OQKPQKQQKR!#qKEV!sp-!#rA-V!xT%T!#rAP!st/KT!#rA0zO4QKS!#[d%W!#r>1W!v^$C1!6NJ$!$0E$u!5WJ$!$9D2SO3SKU!sM-QK!$kG$50!&9v$fY!$9D-5gO!$9<;!#Ye+!tZ&!#Yk$2Q52Q5{!#84&!sb%!}3$!&Vv&!#]:/!/JU4f!/JR,5z!#]:3!sD'!#]:5!&Vw'K!+tZ%K!+tZ6!sM+!#rP5!&V{'K!&$5%K!+N^6!sM+!#]I2mO!#]I:m!sX4JhQ!#mb$!#]=4!#mw'KXeQKXQ5B!#Yu&!vY-!#Tn,_O3SK!%Ok0K!%Ok-!s3&SKZ!vl1KY!vh9!t%-`O3SK!&^}%K!#vF%K!#vF4!sI&!#s7>aO3SK!%Pk$SK!#aG%K!#aG4!sI&!vF-l!#]{2k!sH2!t72cO3SK!+sv$SK`QK_!w#2!sB+aeQKa!#]~2H!5mg%K!+sZ%K!+sZ&!#]~5v!wn+c!sS&!-9=&!#rgF!$:@9A!$:401!#r@1!&Te25!,F%%!$:@a!$R7$!+mAK!sr@Dj!$UVO!$T_[7!2FQB!uK%!,v?3!#_f]!$:+7TQ1[Q6!-nm$!%xV$EQ1@f5!$TQ$WQ!40}&qf!5#T$[QJ!$T~%3!{b,!s+2!$:'B!$9}%FBQ8LO!+78&Q!%F-&8p!1kq%8KQ!']g$fKfPf_!,D[/!$9@B3l!$vK%!#FN$F!#_/$!5X0$O!$S[~!$S[QKD!$S[-K@Q4]QKDQKGQ!#CV$!#@`'8QK5O3SKdO!#@`08!#@`%5O1SKeO3SKfO1SKgQD>QKdQKf!#@`B8!sl'!#@`'!+9d$K5QK!//z&Ke!$S8,Kg!#@`2U!#@`%h!s903O3SKi!#@`4U!#@`'j!s>4!#@`$kO2SKlQ9NQKhQKiQKjQKk!#?jEU!sp-!#@`-U!#@`$m!#@`P!st/Km!#@`0yO4QKl!#@`%V!#@`1V!#@`&;!#@`-;!#@`6RO3SKn!#@`/n!#@`'^Q2RfX!#@`$5c!#@X;!#sq+!#@X&g!#@X&!#8>-!&pG'Ko!}m1!#@o%!#AG'!#@o-!&qm4f!&qj,Ko!#@o3!#A]+JQ5|!#@H/!#A2+!#<V,!#@{$TQKV!#@96k!#@99l!#@9;!#@k4!ut%!#@Q'!s2%!#@E4!&q7'KpeQKpQ5B!#sZ&!v/,74!v'0!#@e%O2QJ!%l\1!#A#'!#@&,K!,5I%K!,5I4K!,5I5!#@>$TQK!+&E4!#@>'!v3-!#?`&!v/1!#?v4mQJ!+#12!$'1&KqeQK!1B{0K!,4@%K!#y>'!#?-4u!vW+!'`d%K!,`G'!#?-B!1Bx9H!$Qlf:]!$O</SKs!#=?BKs!1f]%!#<QV!#<K5T!$OK$1!$OK'qQ1TQ6xQF=!$j+$!#;vD!$No63p!+L|$SKt!#3v%!$|e$!#;#&!#l-&!s@&QKtQ8T!s?&fK!0kKA!#<31k!%Ld1!t2'L!#<3~!#<3K!#<,2!$LZ,!$N:C2O!'Ia$TQ2Uf!+VB%!$-^$1TQJp!sF&!u[$QJ{QJ|O6f_f4f3!-qR$O:i423LR'pB214!4_M%!/ME$40i432!3uK$43!s+$1Q7]e!#Ff$O!/,3&@!s+$A!5p_+Kp!+au&M!&@Z'LQ26Q4<O1Q7PO3!#xS&!'X3$Mi445ATOPR!tR$!#|9$!#dd%!&F1F3s!sLHt!sLHN!$OOGO!sLHP!sLHQ!sLHR!sLHu!$PcBi452SHpB0145i462GR!s2$6!$SjC472A!sR%7!sRE82GL!sR$8!sRE92CX!sR$9!sRE:2WF!sR$:!sR?2!sR$;4Hoff!sT$!&R@$!&S=%i4<2H!#kl$<!vR$Si4=2Hk!s8$=!s~21!w+72X!sLH0!wR21!wR/!sL+1!sLH2!sLCi4>2M!wf%>i4?1!uW%!&LP$Li4@1!v$%@!s7$O!s+$Wi4A2st!s>$Ao").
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
  rmrep st m -> munch W m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' -> W_high W -> rmrep st m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#+&Bp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001XS10g002;S11g002YS12Q!s%1g003>S13O1O1S14O1S15O1S16O1S17O1S18!sA%9g003cS1:Q10Q11Q!sM%;O1S1<O1pB1000S1=Q1=g00ZCS1>g03WcO1g008LS1?f3f2O2g00>8S1@g00eNS1Af4O1Q!s5$gMS1Bf4f3O2!s7%iJS1Cf3!sF'kKS1D!sF/mJS1E!s7%g00oJS1F!s4%!s$'g03YDS1Gf2!s>$3g03ZgS1Hg02M<g02N5g02O`p,4RCa1O1g02QA!s4/Ra!s4+O4S1If5f4!sm$\JS1Jp,2rcf4O2Q1?f8f6O2!u|%!s+/f0Q1Af6!u:$Q1Bf7f6!u5$Q1C!s<+D!s<-E!s2'F!s/%!s$'!se&8f7!se+7!se+!s<,E!s2'F!s/%!sc'Gf6!s7$3Q1HQ1If9f8O3Q!u9'8!u9%<f:!u9;Bf:f9!tH+:!tH+;f:!tH+!s2&F!s/%!u,-Cf;!sW+<f;!sW+!s2&F!s/%!tw':!s5$!tw'=f<!tw-<!tw%@f>!tw;Cf=!t:+?f>!t:+!s2&F!s/%!ti+Df@f?!sK+!s2&F!s/%!t]%>!s3$!t]'Af@!t]-@!t]%DfB!t];DfBfA!t-+CfB!t-%!s/$!s=+DfC!s=%!s/&GfB!s1$!tC'EfD!tC-D!tC%HfF!tC;EfFfE!sx%GfF!sx%E!s1$!sx'HfG!sx-GO2fDQ1AfK!|y&3^:S1KfL!}0'@3S1Lg013HS1Mg00>SS1NQ1:Q1M!~=$>mS1OQ1LQ!sD$?AS1PQ1Lg00@QS1Qg00AdS1RQ1MO4S1Sg00B`S1T!sW$QQ!s?+Uf1g015MS1VfNO1O6g00D`S1WQ1Mf0O2S1XO3!t_%F<S1Yg00E^S1Zg0176S1[f1O1O2S1\!vu$Ng007nS1]g01<IS1^Q!sH%g00NJS1_Q!#5`3Q!#5@&`O1!s$'S1aO2Q1ZO3S1b!tJ%EBS1cQ!tE$:dS1d!tE%!tB$cg00IbS1e!t:+199S1fQ!sL&1S1gO2g01B6S1h!wC$!u%%i!t~$1mIS1jg03`6S1kg03aaS1l!sr&Q1gO3g01miS1mO!#5;'S1n!xg%i201rpB1120i213rid!s3$!{r%LQ1M!s+'!x#+Q!wz'Q1SQ1Uf3Q1VfPO1O6Q!w:%!t,$oO3!sZ>2Q1VfQ!sZ-!uE$p!tx$<iS1q!sb$Lf5f3O3!wC$\IQ1cQ!vA%5O1Q!v<%5!v<%rO2S1sg01GlS1tf3!vx%!sU'3!sU+!#:L%uO2Q1t!sc$2!{s'S1v!{v/i222r2!v%$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!{j%7[!u`$]O2S1wg00<RS1x!v%'x!v%&wQ1xQ1Pg004ES1yg00?U!{>']g00@jS1zO4S1{g00AC!{Y-]Q1zg00BBO6S1|Q1xO4S1}Q1TQ1yQ1{Q!s:+~f1g00C9S20!{}%!w0$x!{x$21O3g00<8S22!w[$M!{b%!wu:g0150S23!uO%f3O3S24!xd-XO3S!uu$Q!{H'8\S26!sU/7O2S28!sI'eQ27Q!|1%!w^$0!w^$2!#8x&N!u]$^!sK,Z!}w$Q!y,$g01=BS2:g01>iS2;f0!|?$@OS2<O3S2=O1S2>!t5$tf0O1!xs&0O1Q2!#:x'!{i$2?O2pB0120!xs'i262a!{t%6i271a!s1$7Q1wg03BdS2!vC'2@!x7+2@Q1P!wC,2@O4S2A!wW0!s:%Bf1g03DJS2C!wW,2@!wW%DO3Q!wR/!vm%2=!s+$!vV2_Q16O1S2EO2Q!vR%!vO-!s<$1Z!~H'S2F!u[582gh!uP$8i291b!s1$9!#:|&?fMfKO2f0Q1KfNO!~g/!~,<1!~,-XO3Q!#3c&!#3^$!#3WWS!st%!#3MET!sP%pO3Q!}z1!}t%!}l%!}f%!}^+!}8'!}L7}Q1~f1Q20!uH&21!wb2!t^<Q!{|%S!{|-GQ!y|5!yv%!yq+Q!yl:2AQ2Bf1Q2C!tW'!y;4GQ!xM5!xG%!xB1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-H!x0hR!x0:H!x0FQ1?fQfO!}J%!x6GT!x6pW!x6LX!x6|U!x6YW!x6-I!x6hU!x6:I!x6H!w>PX!w>LY!w>|V!w>YX!w>-J!w>hV!w>:J!w>DQ1?fUfS!|L/!wDGZ!wDL[!wD|Y!wDY[!wD-K!wDhY!wD:K!wDF!ubJZ!ubY\!ub-L!ubhZ!ub:L!ubBQ1?fYfW!y~%!uhG\!uhY^!uh+!ueh]!ue9!tTC_!tT-!v5B]!s%$cQ1ef1!#Fk$MQ!#Q|-2Ng03ca!#VR$\f2f1fDf0O6pB0000i2:1n!t,$:!s+$7!sw&!s\$eZ!sW%O3!tG-:!uu%g01C[!t4&!uH$cQ!#Tl8!s%Tg01EHS2OQ!s%812Q!sA;!sS6!#QH$2P!s,%Q!s,%R!#VG+!#VM%2S!s93!s$US2T!w>/!v/$!s5'!v9k!ue@!u:fO2S2UO2!xr$>g00NhS2VO1g02KWS2WQ1If_!y|$4S2X!z3&2g00cOS2Yg02h;S2Z!#YJ$O2!zD1[g03gE!sh%af`f3!zH$IfHf5f3Q2YQ2Zf2O1O1f0O3O:i2;2HB!zQ$;i2<2RC!s2$<i2=2cs!s2$=i2>1A!s1$>!u$%Q2VO1Q2XQ2[Q!t|%!t6$O4!#9,3=!s+$>g01MUS2\Q1Af_!{-&Bf_f]O2S2]!s5$!}y$!s0$D!s?'^!s5$E!s5'_Q1F!s2'`O2S2aO2S2bO2S2cO2fXQ2\Q2]Q2cQ1@!te&^g03i5S2dg03jmS2e!~O$4!#X0$m0S2f!sL$Q1eQ2d!yS3!{k%!{A'g!x$%S2h!s,%iO2S2jg03nRS2k!s~+Q!syF2PO1S2l!y#/S2mO2S2ng040CS2o!tv-423S2p!s{E!s++!u#&qO1S2r!t3/O1S2sO2S2tg043TS2u!u,-!t0B2OQ!ss5vO2S2wg045HS2x!ss&!w@&!tz@l!sp3yO2S2zg047:S2{!sp%!#X/&Q1Bf`f^O2fT!z+'Q2dQ2efa!w;1aQ2jQ2kfb!s=4nQ2o!s=-p!s=&tQ2u!s=6wQ2x!s=&!t>%aQ2zQ2{!s:%!te,!t/'b!tF&c!tF1b!tF&c!t/1b!tF&!s=5!tF$c!tF-b!tF&c!tF,Q1BfdfbO2f0!t5&d!tL&e!tL1e!tL&f!t51e!tL&!s=5!tL$f!tL-e!tL&f!tL/!t,'f!t,&g!sn1f!t,&!s=5!t,$g!t,-f!t,&g!t,'Q1Bfhff!uQ-h!t3&i!st1i!t3&j!s=4!t3$j!t3-i!t3&j!t3,!sU'j!sl&k!sl1j!sl&k!sl-j!sl&!s:$!tw%lfj!tw%!s[$l!sr&m!sr1m!sr&n!sr-m!sr&n!sr'!sS'n!sS&o!sS-n!sS&!s:%1Bfpfn!tE-p!sY&q!sY-q!sY&r!s:%\!s=,!|A$s!tp+f!s=&!yS$!s=$S2|!s@0!wB$!s@&}!tw,q!uc&!s@&~!s@0!t^$!s@%30!ta2!s=&1O2S32O2S33O2S34O2fD!tl,fAg01N0S35!#ip&!#4:6!s2D14O1S36!#3n137!s1,8!s@19Q2Yg00\cS3:Q!s%~!s%~!s%Yg00]BS3;!u}%<O1S3=O1S3>O1S3?!v='@O1S3AO!vm2B!s71O1S3C!s95D!s95E!s95F!s93!s$SS3GO1S3HO2S3I!#DQ3eQ39Q2iO2S3J!sC/g01ODS3K!#IW,]f0i2?1xpB012?!s9%Q1]g01OiQ1c!#Iu$O1i2@1y!sJ$@!sP%S3LQ3IQ3Jg01PGS3M!sz'!s%/e!t-$!t%'!s19e!t?+J9S3N!s1%PmS3O!s?+QPS3PQ2MO4O2i2A1m!sb$!#C+$:S3QQ39!s%$NQ1]Q39O2Q3HQ2ig01R4S3Rg007OS3S!tg,2YQ2Y!t_:3S!so&2Yf0O1!#M>%?S3TQ3GQ2i!sD'iO2O<OB!#H^-!s0+!sI%!#F%-3UO<p-0!uF%``S3Vg01\8S3WO1Q1>Q3WO1g01a^S3XQ1]f!sZ$Yg01bZS3ZQ1]!sE$c8S3[g01c\S3\!s;'dGS3]g01dfS3^Q3^g01eFS3_g01jnS3`Q!sQ&Q3]Q!sG$Q!sB$efS3a!sB:fJS3b!tz%idS3!y&$2T!yV$gXS3dg01g5S3!x%%3O2S3fO4g01hbS3gO7g02fWS3h!t+7f3O6O7S3ig01iBS3jQ3^O1Q!tY9Q!tT'h?S3k!xL$c!xR'S3l!s4&!wQ$3S3mQ3dQ3fO4Q3gO7O8g01l5!s},_O2S3ng01lWf0f2!wk$jQ1mO!#qC$jg01nIf0f2O2Q1mO!u\$o5!uY$Zf1O3O4S3oi2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1!yZ$Ei2F4__p!s4%F!x}%Q!#RE$2Tf0O2!xe%pQ1cQ3Jf1!#TJ/E!s+$Ff0Q2U!yq,fFO3S3qi2G7__arith!tG$GO4!~g-YQ2Z!#;V&1O1S3r!#M_0e!#tW&dQ!sA4!#<F%|Q34g0492S3sQ1Ifpfr!#<>-f=fZfYfFQ2jg00KgS3tQ1_!$8F$3uQ2Yg01M5S3vQ19!#<q&2!|#%wg01I[S3x!}0$vQ3Sg04:^S3yQ3;Q3FO2S3zO2S3{Q3S!tw'jQ3tQ!t#$!}Z%S3|!u-1!~z'}Q!t#&FQ3}Q!#<V'3J!sg+Q3FO1S3~O2S40O2S41!}o042!sY3!#=:-2qO1S43O1S44!vy$45O2S46O2S47!#7=/!#6s2!#6n+3LQ41Q47Q!#6B^3Q!to$J!#5[&JO2Q40Q46!s|93t!s|E!sJ$!sS$!sy%!#76%Q3PQ3t!#8f%4!w0&!#72%Q3u!s%$!sW%uO2S48Q3~Q45Q3RQ!#7$KTQ3F!sZ$!sn$45!#6h$S49!#6m:!#6['Q3VQ!#6Q-Q3YQ!#6=%Q3[!#3i8iQ!#43FQ!#4-%mg01kRS4:Q!#4<+!u_$;!s4&!t}$3S4<O3!#4>1Q3nQ3o!#3@$!#34$!#3'$!~{%!~s0!~b%47!~b9Q3q!~D+4!}t,jQ40!~733{g04;:S4=!{i$;O2S4>O6Q!}@$g04;YS4?!w`$9!}0$2=aS4@ftg04<5ft!|o+O2i2H1i!ts$HS4AQ3zO4O2g04=[S4B!sh&!s>'6!}^-w!#3W23O:Q2\Q2}Q33Q!#3T/!#HR&f9!#3T&n!}]-!#3B$o!#3B,4C!~<'!~z/nQ!~k:4D!~k,4D!~k,!#5|%mO2S4E!vb$S4F!~c1G!sQ&4EQ!~;%H!~;NFQ4H!~;c4EQ4E!{w'E!~;+!{y~!{yM!s+%!#<|'mO2O3Q!{fhH!{fFG!{f+n!{f8Q!{V,Q!{Q00UIS4Ig04>:!{O/1!{J'J!{J&Q!{E,J!{E2nQ4C!{E;~Q32g04?_S4K!{J-!#P\&f5!{J't!{D'<!#Pw&2O1S4LQ!#;Y,Q!#;T%DO2S4MO2S4N!{X-!u4,!{\7O!so'DQ4O!{\4sO2S4P!tQ$DO1S4QO2S4R!{d1!t7'4PQ1_Q17O1S4TO2S4U!{lNRQ4U!{ldPQ4P!{l'PO2Q4QQ4T!#9RRD!sZ$!sk%TO2O<S4V!|U~!|UZs!|U$!#9J%!w4$W!|`fU!|`FS!|`+tQ4Q!|`34NQ4=Q3D!#9C%X!|k&<!|k'<!#CH$AJS4Yg04C6!|k8ZQ4M!|k/<Q!s9'6!tK-L!|k:30Q31Q!|f0!#Z&&f1!|f'w!|f-x!|f,[!{u&!|P0w!|P@\!|P-\!|P4vO2S4]!vH$S4^!|H1_!|H'!x2'`!|@N^Q4`!|@d]Q4!#CH&4]!|@+!{W~!{W\v!#9-$!{Lg`!{LF_!{L+w!{L:!{A8Q!{<$D_!{<8a!{<5a!{<2wQ4[!{<6fD!#an+f0!yz4yO2S4b!{7$BO1S4cO2S4d!yb0!z#&bQ2EO2S4e!z#NdQ4e!z#dbQ4b!z#'bO2Q4cQ2E!#7ARB!sZ$!#YW$E!#YW>!ze~!zeBy!#7>,!w1%f!zpfe!zpE!xO,!#T~${!#T~'4g!#T~9zQ!sA4O4!s$,Q1BfsfqO2ei2I2C6!tg$Ii2J2C5!s2$J!#OM$n20010!s#$12!s/&i2K1H!sK$Ki2L2C4!s2$L!sW+1!sW3!sR'M2C3!s2$M!sREN2C!#7'$N!sREO2C!}>%O!sR=Q2\!#|k&2bQ1!#|$,4FFS4hg01[XS4iQ2Vg00SeS4jQ4IQ1ZO1O1Q3VQ2VO1O3S4k!#mn%!se+H@S4lQ!s`&4J?S4mQ4Y!s`6n!s`3KcS4o!s`'2A3S4p!tB$a!s`3q!s`3MSS4r!s`%Q!s[$g04OOS4s!s`3t!#zH,4s!sX+g04QM!y0'!sW0u!#uZ+Cf^O1fP!sf&`Q4hQ!ut1aQ4lQ!uM1aQ4oQ!t~1aQ4rQ!tW-a!tW$u!#vj/!s?$b!su5b!su5b!su2b!su/Q1CfbO1f!#qI&d!sy5e!sy5e!sy2e!sy1!sM'f!s`5f!s`2f!s`,Q1Cff!tY-h!sd5i!sd2i!sd/!sK'j!sK2j!sK'Q1Cfj!t/-l!sO2m!sO'S4v!#uw+m!x55m!vC'S4w!s<0!t~%S4x!s<0!t3%S4yQ4vO2S4zO2S4{O2f@!t%%f=Q!#u'7!#te$!#t>14|Q2YQ3>O1S4}O2S4~!#:x6|!so$4O1S50O2S51!#;$M~Q51!#;$c|Q4|!#;$&|O2Q4}Q50!#;$R>!sZ$!sk$50!#;$~!#;$Mc!uI+!s1%!tg$!#:rc51!#i8HBO3S52!#;,2|!#;,%4k!y9$53!#;%84hQ!sA4!#i%$4wQ4{f@!{=%f9!zM0!#|-'!$:G'!zY,7!t>%!y~$5O!#vs056!zg$:Q!#y8%57O2S58!zl656!zl$3O1O2S59!ziM58Q59!zic56Q56!y|'6O2Q57!t]'!znS!ub%!sd,!#u0$!uQ'O<S5:!{$~!{$P!u`$!s1%!wB-;!{0f9!#B|9!zu4!y7%2ZQ4n!y7%<!zu:lQ!sA4!zu&xQ4zf@!#6v$f5!#6D>!zx%54!zc1O1S5=!ze$@O1S5>O2S5?!z`7=!#i/$5@!z[N?Q5@!z[d=!tJ$!z[%=O2Q5>Q3u!zVS@Q3uQ48O<S5A!z?~!z?Q=O2Q4!z/g@!z/L=!z/'q!xi%B!z/:oQ!sA4!z/&yQ4vf@!#=i$f1Q!$3RC!$3L12OQ1!$3A1!zM3CQ!zE%D!zE7C!zE&E!zENDQ5E!zEdC!tJ$!zE%C!zE+!yd~!ydSC!ydkE!ydLC!yd't!x$%F!yd:rQ!sA4O4f@!#EC$!#Wf/_!yX6!#<F4G!y8&H!y87G!y8&I!y8NHQ5I!y8dG!tJ$!y8%G!y8~!y8\G!y8kI!y8LG!y8'u!x$%J!y8:sQ!sA4!#Vw+i2P2G!#Va$Pi2Q2G!#V<$Q!#Vm<!sF$Ki2R2G!#V<$R!sRES2G!#V<$S!#V<DT2G!#V<$T!#V<@2^Q2aQ1y!$`z5y!$`z1a!$`z'fOf2!s}$3!#Ro,g00akS5Kfbf2O2S5L!#Tx02TA!vX'!w-$M!sE-@fbg02UhS5N!%2p$O1!sD'j!sc%WNS5O!$XB%1Q4kO3!s$$4Q1@!{j$!%'<%f0O2Q1Yf0g00FXO!tV$!#UA&!}u%eQ5Kfdf4O2S5Qg00J?S5RO2Q3tg00LDf1O2S5SO2g00R1S5Tfdg02Y6S5Ufdg00H>S5Vf4!sn$RQ5SO2S5W!#UI$!$XO&i2U1k!z,$U!v9'!sU$L!#9w212Q!$^d0S5XO2!#Y0'ZbQ3Dg02\FQ3D!#3$$!#Ww'5Y!#Tu2bQ5Kfcf3O2S5Z!v[&!w&2cQ5Nf2!v}5Q5O!$[[$!vx7!v]+d!v],ef5O2S5[Q!vX$5SO2Q5TfeQ5UfeQ5Vf5Q!v23!v,0b!sm$ZQ!ud$!u@%g02GUS5\fdfbf4f3O4!#X;,5[!uF9eQ5Nf4!uF94!uFDg!uF,hf8O2!uC1hQ5UfhQ5Vf8!uCA!sj'ff6O2S5]!uL/!tA3h!tA,if9O2S5^!tD1iQ5UfiQ5Vf9!tDAf!sm&gf7O2S5_!tD,Q5\fhfff8f7!vc$!tN/j!tN,kf;O2S5`!tN1kQ5UfkQ5Vf;!tNAi!sm&jf:O2!tK,g011Jfkf;f:fdf9O5!$kUJ!%6T&<O3Q1Vfl!$ow+5a!sa']Q5Kflf<O2S5!yY$!%5#&6!sc,S5cO2O3S5d!~q+Q5cO2S5e!s7'eQ5c!%6P$!%6i3!s?'!%6i&2>!sE$YQ1Z!t;&O2S5f!sZ0!tS&!s^-c!tj/9!#9%0S5g!vt%S5h!v}&2O!$n7'!vLS=!vL%m!vL-i!vL0mf=O2S5j!vL7=O3S5k!vL%l!vL-kO2S5m!vL-k!vL;k!ul-!uE5Q5\fmfkf=f<!zG%!uLK?!uL%o!uL-n!uL0o!%K0$!uI5?O3S5o!uI%p!uI-oO2S5q!uI-o!uI;o!uI:!u1J@!u1%p!$|;'S5r!u10p!%Le$!%Fb&!u1,@O3S5s!u1%t!u1-sO2S5u!u1-s!tp&g!u13s!%>e5Q2:Q2;!t8%!|+$vO!$k+$!%I]$bQ1i!uZ,!u^$5\fqfofAf@!w{%!ujEB!uj%r!uj%WQ1Mf3!u>%w!uq0s!%N^$!uq$4!uq/CO3S5x!sY%y!uq-xO2S5z!uq-x!%Ad-!$E4$5{!u}3x!u}=4!u}+|!u}&!~8'4!}R%}!sq0!tv&!~864O1Q!tH%!~8/~!vi2!us/t!%Q0$!%I/'!us+DO3S60!us$6!$x0'ZQ60O2S62!us,60!tW&r!ug2!s?+!ug65!ug'63!ug25!u%$64!ug35!ug4s!u[065!yD3ufsfEfD!yD+!ue$v!%S@$!ue$7!ue/FO!y2%66!ub,!sC+GO3S67O2S6!%Cr,6!%GJ/!%Ps$6!}n367!u{=8!u{+:!u{28!uI%;!u{38!u{/S6<!xg,8O1Q6!#7y26=!xe4!uN1HO3S6>O2S6?!uN->!uN/9!uN%@!uN3>!uN=9!uN+A!uN29!te%B!uN39!{499O1Q!tH%!uK/C!xU1yfwfIfH!xU%!uU1JO3!um,e!s>,KO3S6D!u\/<!u\%E!u\3D!u\=<!u\&!uY2<!ts%F!uY3<!x%1G!u\,<O1Q!tH%!u\/H!x#5!u8-LO3S6I!u8/=!u8%J!u83I!u8==!u89=!tO%K!u83=!wk9=O1Q6!#Q61S6L!wi/}f{fMfL!wi+!u?-NO3S6M!u?/?!u?%N!u?2!sX+OO3S6O!uL=@!uL9@!tf%P!uL3@!uL9!s=$!t^$@!t^%!$3}1S6R!we0!tu4PO3S6S!tu=A!tu9A!t'%T!tu3A!tu9A!tu+A!tu%U!tu3V!wM+p+01Bp+01@fQfP!#5m,!u,/RO3S6W!u,=D!u,9D!t;%X!u,3D!u,9D!u,+D!u,%Y!u,3Z!vz-!tM-E!tM9E!s[%[!tM3E!tM9E!tM+!$l^$!tJ2\!vO-Fp+01DfUfT!vO%!tZ-G!tZ9H!sk%]!tZ3H!tZ9H!tZ+H!v%%^!t]3_!v#+!t1'I!s?%`!t13I!t19I!t1+I!ue7a!uc+Jp+01HfYfX!uc%!t>'K!sO%b!t>3L!t>9L!t>+L!t>7cO2!so3M!so9M!so+M!so5!u&&Np+01Lf]f\!{811[fO!s|9P!s|+P!s|6!$'?&p+01OQ5Kp+01Qf`O2S6d!#UC7!sG$Q5Nf_O!#UF7_O!#UF0S6e!#UI3!sj%1!#Ra%p+01SfbO2S6f!#Rd+S6gQ5T!sB$Q5U!s-&Vfb!#Rm%S6hO2S6i!#Rs0S6j!uE/1eQ6dQ5XO2S6kQ5YO4S6lO2faQ6dQ6efZ!#gt+6dQ2YQ3CO1S6mO2S6n!vE0!sK+1_Q44O1S6oO2S6p!sK0!#g^?6nQ6p!#g^b6dQ6d!#g^%6dO2Q6mQ6o!#u7RC!sZ$!sk%o!$+WAg01RYS6q!#61+`O3S6rQ1afEO3S6s!ud$Z!z8$S6t!s4'!#6b,aO3S6u!sG$!#g0&S6vQ6qQ1[fR!zs&S6w!sa'!s;$O2Q!ss/1[fT!sP+xO2S6y!xf+!sv$zg01U2S6{Q1[fS!sQ+|!#4q%1]Q1a!#?r%}O1S6~!s<'!t#&eQ3tQ1ag01USS70!t?/O2Q6xO2!%C\&S71g01V0S72!te073!#3H&!s4$!{Z%!u6-U!sO+5O2Q1YQ75!v2176g01VWS77!sU18!s~$!u4$2S79!#5q&a!s~&V!sO+:!zg%7:!sQ$!s~,;g01W>S7<!sU1=Q6}!u|&!ug%W!#3G-!sc'>g01WdS7?!sH/S7@!sc,!tU%X!sA+A!s5&!sj,Bg01XJS7Cg01XfS7D!sW1EeS7FQ7EQ6{!yL,hO3!sE&GQ!wt+!sD+iO3S7H!w}+Q70Q7H!wt'1^!s3,!tS,IQ72!s>'S7JQ!wh2!t%+jO3S7K!sM&L!wq&L!wq2MQ77Q!sL+NQ!w]2!ss+kO3S7!#CD$S7P!wf&P!wf2QQ7<Q!sL+R!w]0!sp+lO3S7S!wf5TQ7?Q!s?&S7U!w]0!sc+mO3S7V!sJ&WQ7V!sf,XQ7CQ7DQ!sE+YeS7ZQ7Yf4Q3Ng01ZQS7[g01[7S7\!{F'O2Q74eS7]O1S7^!vg9nO3S7_!s|&`!vg&`!se&S7af;Q!sf%b!|93`!y1+c!s]&c!s]+d!#690]Q4iQ3Wg01\dS7eg01]PS7f!$}2$^9S7gQ1]Q3>O2Q!s<$Q!s7&<O2S7h!s:1!$6;%2!s6';O2S7iO3O3S7!y+$kg01`4S7l!#lq$3WO1O3S7m!%%]-@S7n!sz$!s+$!%%i$4O2S7of2g01b<S7pQ1]O1O4f1!sL05O2S7qf3Q!sG+S7rO4S7s!#x0C!#w}EeQ1]Q!%E-&2S7t!s9'gO2S7u!#x8%!%%n$2!sL+v!#xH%S7w!#y;+!tSW!$5R$ZO2S7xg01jGS7yQ7t!t,+z!t,a!uZ-1!w4${!tA'!y]$|!uU%7u!t>+}!t>afg02eLS7~!tI&7tQ7{O3!t,'80!#|aOf!t{&6!#da$81!t{$!wB'O8!s$%!#|j@i2V4__x!#fr$Vi2W4__x!#zo$Wi2X4__x!#{Q$Xi2Y4__x!#{k$YQ!|]21cQ1ef2f4!%'z%8!}7$1Zf3O2S8!#E-%f!#:Y$f6O2S84!#3w$f3!s?$f6!u:%!#B7%f4!uL$f5!#~C,!s+5!#~U&V!s+$W!s+$X!s+$Yf0!#F<%bO!#e~/qO3Q1[fb!#@@/!#D{$bfqO2fAfFfRfZO9S86!$#Q$i2Z2H0!s2$Zi2[2H!s>%[!#Cd%!sc%_fnO2S87!u,$!#Ce-ei2\3H1!sf%\i2]2H9!s2$]i2^2H8!s2$^i2_2H7!s2$_!t+%i2`2H5!s2$`i2a2H4!s2$ai2b2H3!s2$bi2c2H!$%G$ci2d2H1!s2$d!tz%!s+$Ki2e6__sat!sf%ei2f!s6%!t&%f!$&#'!#FI$2ZQ6e!#Ig4!$6Y%6jQ6lQ1]Q5PfcQ6gQ6ifX!$$-$!$`p/1eQ6f!v%%!%/^$2hO1S88f1O2O2S89Q2YQ3EO1S8:O2S8;!#G\589Q88O2S8<!#GTL8;Q8<!#GTb89Q8!%<&&89O2Q8:Q88!#GTRE!sZ$!sk%8!#GTAQ!#GO-bO3S8=Q1afGO3Q!#GA7cO3S8>!#?B/!#G>%!#E,&!s['!s8$!#G;-7!&@41Q!#Fy$!#De&Q!#F`-V!#F`,!#Cr%!#D5'8?O2!ss$!#>Q&Q!#FV$!sG'Q!#FH4!#D4'8@!#=5$8@!u91!#F@$!#D}'!#AS-7A!#A;%A!#A;/Q!#Es$!#DB&!#Ep2Y!#Ep4Q!#Eh$Y!sX4!tr%Z!sX+!s2$!s\,CQ!#EU$!sG'S8AeQ8AQ6{!#CV&!vY,7O!#E80!#C%$O2Q7P!vN1!s@&!vJ3!#Bu&8B!vF&B!vF4!#CY&!vB0W!vB&W!vB4!#C+%!v>0!#BB%!v:2!s<'!#D>7oO3S8C!sG%8C!v;2!s?&S8DeQ8DQ!#Ce:p!#Ho&8E!uT&E!v=+!#CX3b!w4+F!sS&F!v%'!$8<$!s%24iQ3WQ7eQ!#CQ'!%Ae%_K!}?'!#C+&?O2O3Q7kO3Q!#Bw0!$;%'!#Bo-7of2!#BN%6O2!#Bb$rO4!#B@C!%EB7Q!%D798O6!#>6@7vQ7y!$Ow+!$F<'43O!$3H&8GO2!#>?&7!#ASe7{!#Cw&qO2S8H!#AH%!#B`&!t0`7xQ7yQ7{!srg!t|&uQ!#C;&8H!s}hfQ!#C3+{Q7u!#C3'!$q$T81Q!%;k-!#:{$IQ7vO3O3Q8I!vy2!#CF&!$A4GV!#C8$!#C0$!#C$$i2g4__x!$oj$g!s+$F!|D91@f6Q1Yf1Q!yT$!#<o%f4f6O2!&V/$YQ1Zf5!s@+!#wT$!&RX$NQ1]f4!s<$f8!|b$!#>D,f5!#>C'88!&T@$!un$f7!#C^?!#CdC!s+$g!s+$F!#u#&!&P,$fQ1dfd!#Cz0s!#Cz$d!#<f-fB!#C?%dfsO2fAfCfHfTf\O<!vz$G!#Ay,[!uH/!s\&afpO2!uR/?!uR+!#Am/!sg$\!s+$]!s+$^!s+$!#Cj%!s+$`!s+$a!s+$b!s+$c!s+$!#CL/!s+$!st%!#C8,gQ8:!t?2!sA,!$FT%!#eY0Sg02?MQ6h!#e\0!sE/BW!sE@D=!sE4!$C%$0X\!s@%1!s@4W5!s@4!$DB%Eb!s@,!$@l'!s$-!#E_4!uW36i!#F+7i2h2Hk!{\$h!s+$UfaQ6kQ5YfU!#f=,k!%-d$8J!#f56k!%-a$8K!#EWMJQ8K!#f,ckQ6k!#e@&k!%-aHQ6sQ6vQ6wQ6zQ6|Q71Q73Q76Q78Q7;Q7=Q7>Q7@Q7BQ!#^s$7GQ7IQ7JQ7MQ7NQ7QQ7RQ7TQ7UQ7XQ7ZQ7YQ7^Q7aQ7bQ!#Y54!#Wd+Q!#VgD!#U\D!#TwD!#T%D!#SDQ!#SJ05XO!%0{-!#SLQ!#7&:!vT382Q83Q84Q8!#MC+f4!$Av$4T!#RN^Q!#Qd&!#3<,!#4g,87!t3,!#4O~!#4O1k!}[&5Y!}[8!$S@$i3RB!&#^$ii2j4RBAL!s4$j!$RoDk3RB!s3%k!sSEl2NK!s2$l!sREm3Sa!tT%m!$SqDn3Sa!$Sr$n!sSEo3Sa!s3%o!sSEp2Ca!s2$p!sREq3Hr!sS%q!sSEr2!sR&r!sR712?000i2s1!x@%si2t2A!#[\$ti2u2A!#[v$u!t7Ev2A!v9%v!sR?2120i2w2H!tc%w!s+$!#@H$7Q2^eQ2\Q2_Q2`Q1y!&7u5y!&7u1a!&7u'fK!$WO'22Q1<!s%$!$S9,!#;g/fcg04S1S8L!$S+2mf0!#:?-S8M!$P`$NQ1]g04TWS8Ng04U5S8OQ1;!$W+$_Q2QO1S8PO2S8Qg04U_S8R!t%$3O2i2x2w8!uY$x!$Ip%!tl1cQ5Q!tl0dQ8L!&`d$O1Q!tP/Q8QQ8R!sA$3!$HL%xg03J3S8S!$SW/!t,/eQ5]!t,0fQ8L!&aD%!t,85!t,%!sh,fQ5_!sh0gQ8Lf6!vX3!#=q2!s|+NQ!vK%1O2Q8PO2Q8R!sd$3Q8S!$Qy/!$SC&5^!t=0iQ8L!$=Z$!t=/3!t=C4!t=-9O1O3g01L[!wD3jQ5b!t<0lQ8Lf;!v==;!wD/f5!%,q+iQ5`!sp0kQ8Lf:!u-35!u-C5!u--:!u-%3H4!$Ss;!$S>$!$Rf$!&_$$!$Ra1!&^x,!$,=,!s?'!$4D&5fQ5gO2S8TO!$;p'O!$Qg8!$Q2$!$PZ$!t@&!$PU0!t@:k!t@-!t57!vf&kQ5j!vf0mQ8L!$>G$!vf/7!vf3!$Q1'!$PT$!$P#$!tn&!$Oz0!tn:o!tn<!sj$r!s+$t!s+$v!s+$!$Nm0!sc%!$Nm5!w-01\!$NJ1!ul&oQ5KfqfA!$aN&!ur&qQ8L!$<[$!ur/;!ur6!$ND$!$Mo$5|!s+$!$Mj0!tU$!$M^6!xv1}Q!$LO0Q1@Q!$Kx$6!sG$!$Ks1!sc%!$Ks5!s|064Q!$Jp-!uj&sQ5KfufE!uj2uQ8L!$;I$!uj/?!uj6!$J|$6:!s+$!$Jj0!tM$!$J^6!tf1;Q!$IL-!s9$A!s+$!$I80!st%!$I+5!st1BQ!$Gu+!uZ&wQ5KfyfI!uZ2yQ8L!$:z$!uZ/C!{:7!$;g&;!$;g%!tg'ZQ6DO!wS/D!tu&E!tu3D!tu2FQ!$G6+!st-I!st0I!st&!$G%5!st1KQ!$Eu&!ui&{Q5Kf}fM!ui2}Q8LfL!ui3G!ui7!t^%M!t^0O!t^&Q!t^3O!t^2PQ!$D{&!sd-S!sd&U!sd3S!sd2TQ!$Cj$!$86+@!#Ua%BfQ!uH1!s;$Q8LfP!uK3K!uK:eQ6W!t>&fQ1dfC!#`Y$!tc3!#Ww'SO3!tm2XQ!$CR$!sV9T!sV4[Q6\!uC/D!uC&FfU!uC5FQ8L!#m^$!uC/O!zS9!tI2V!tI4]Q6_!tw%6`Q6a!tR,H!tR&JfY!tR5JQ8LfX!tR3S!~[7bQ6cf]!ss&Mf\O2S8V!sv3MQ8Lf[!sv3V!sv1S8WfR!#V++8VQ2YQ3AO1S8XO2S8Y!#te6VQ1_Q36O1S8ZO2S8[!#V<MYQ8[!#tmcVQ8V!#t$&VO2Q8XQ8Z!#tmRA!sZ$!sk%Z!#tmN\!x_$!$hi$!}f$!xl%!#lv3]O3S8\!sD$!#tr+{Q!s9&!$<-+2E!yQ$S8]O1!s9'!sj'^O3S8^!un$tQ2EQ70Q8^!sy&Q1^!s3,!#q'-!s;&!$;|%2EO2S8_!#5E+!tr/_O3S8`!sJ&a!sZ%8a!u&177Q!sI&Q1Y!t|&!}=%!s4%^Q6r!sh&b!v#%8bQ!#qV2!sI&Q8]!uY&70Q6u!|G,!#qV+!s<'!sP+1^Q8=!s:&=!#qI2!s?%S8ceQ8cf4Q3NQ7[Q!$6N$!vE&8_eO1!uu08!#:]$S8d!uh&d!vq+!zR1!#p|0!#pg&=O2S8eQ7j!#phI!$3|$f2Q7oO4S8f!$4M13O2S8gf5Q7qO4!#q$E!#m;G!#o9%PO2S8h!#[81!#nEe8HQ!%^B&8h!#nEsuQ8H!#nEX!#^'&!~0$!#]~6!#]|k1c!#]p$2E!#]k$!zk%f2!#mn$5!#m>+f3!t\$f4!#^79!$1YFV!#l]0eO3!$#p'!#4V'!#8\$VfeO2f9fBfNO!$0H$!#^n%!#7c%!sL%TfcO2!te$!#^i4!#^EAi2y!$0+$!$1Z$y!#^I'!#92$2ZQ8W!#^I7!vh$!&+|$!#^6C!s+$!#^/Ez3Sb!#][$z!sSE{3Sb!#ZH${!#ZtD|3Sb!s3%|!sSE}2Cb!s2$}!sRE~3Hr!sS%~!sSD302!sR%30!#][<!#]V$f0O4O4i313H!#Yj$31i321R!s1$2!w6Hx!t2B0i332H!t^%!#^h$!#Z{$9Q2_e!zX$!'$@Ca!&me+5vfK!&eS%0O4!&`X$WKS8i!#]N$1[f2O!$YV&!%11$4!}6'!#7p%!$<4$j!#w~$5{!#7f$Ng04XlS8kg04ZUS8lg03T4S8m!%-=$!'P1$4\>S8nf1!#7Y$@g04]gS8o!%,M'1[f6O1f3!#C'$1<Q4Y!t\$3VQ1<O1S8pO3S8!%`a%!tZ%!tK$Yf2Q1_Q1`O1S8rO2O2S8s!~U1i341vpB1134i351o!s1$5!#<>$!ur%cQ!'?r&u!ui/!u_'1r!u_&Q8kQ8lQ8m!%/I$!tP$!uK-Q!uF%!%1z$[f7!uF&!u+$!tc3!t^%!tY%g04_KS8tfefcf5f4O4f0!th&!so$5O!tR$!th669!th4jf:!th<!%'9&:!thKfEf8f7f6!#Oo%!$b3&7!#3r$!$a?07!$5--!#>:,d!sU-c!v9,!y~&!%[N$8u!#4j0!t#$jQ1kQ!'GT$7O1Q8uO3Q!'GO-Q!#SZ$1@Q6<!t>08!t>'6=!so3!$vj%!so/Q8tfjfhf:f9!$di0:!u\7;!u\<;!u\4;!u\+!%]^$8v!u\A;O1Q8v!tk11@Q6G!t60<!uT+H!sg3!$t=%!sg,Q8tfnflf>f=!$e93>!u@<?!u@4?O1Q!$r5$!u4=!sJ&!tK-!sz/@!u++R!s_3@O1Q6Q!s_+Q8tfrfpfBfA!#TO,1dfB!te4CO1Q8U!teA!sJ&!t++1@Q6Z!sK3DO1Q6Y!sK&Q8tfvftfFfE!#SS,1[fF!x>+F!#<]4!sy3G!sS+GO!}=&mO3Q2\!~8&wQ!$mX%6^!#3z7!sa$J!t6%O2S8w!~D0|fL!~D2S8xQ!~G+{!u$&L!~G%S8y!#44GaJQ1Ifx!tj/fBf_O!&~X&8wQ8xfE!#9:/!t@&|Q!t2/!s>,}!tX&MO1f4!#8'-3O1Q8pO3!#7x-!$25$f3Q!#7p$!sl5NO1f5!sl/4!sl64!sl%4!sl&O2f0!sm%!#YW$!sp%OO1f6!sp/5!sp66!sp%6!t^'2\!so,A!so&QO1f8O2S8z!sr,7!sr&S8{!su/7!su%7!su&g04c7!te'p!$x0&AQ8zQ8{f1fifUQ8zQ!&5u'8{O2O1S8|!#V;,zQ57O2S8}!#V36z!%ew,8~!#V0M}Q8~!#V0czQ8z!#UC&zO!%j;/!%iC?!$JS%QO!$JS2Q!u0$!$jh1!$j='90O!$Jb6!$kZ&!$Jb/!s[$!$Jb0!sn'O2Q90!$J_3!sD'!$G;%6yQ1YQ6x!$C}&!sQ&7Q!$L[-!$G+/!$:E%75Q!$JH5!$LV+!$F^&8?!#TP1!$L3-!sL,@Q!$Ka$!$J04!$LE'91eQ91!$Fw/!$K}$YQ7A!$F59!#T118!#T:'hQ!$ay$!#T1@8ff1Q8g!$E_r6!$E_H!$BA'!#S{g3fQ!$E5v!%\4'!$2{W7vO3Q!%q$&!$By1!#SsW!$Ba4@f4Q1Yf1!'q2$!#3W$f1f4!$BZ/!s@+Q1ef3!#6v$!#3w&!$3;;!#T&<!$Ak+!z_$fQ1df!&1O$!#3#'fAQ!$RM$f?fCfO!#Su7!#7=$XO1!%H_$!t_'!#S|T36!#S|$2pB2136!#S|+zQ8!&Wa1eO3O9f0O4i372HvpB0137i382Bt!s2$8!#Ot11!$,~17i392Hc!sR$9i3:2Ho!s2$:!s+$4!s+$5O4i3;2_H!s4$;i3<2!$4P$3<!#T7C3=2L!s2$3=!sRE>3!$5C%3>!sSE?2!$5B$3?!#Sa>2127!sX$;i3@3HWr!sY$@!sY=i3A2r!s_$3!&c;$hi3B2H!s^%!'8&$!tQ%1Q2`!%cy-3C2T!{Y$3Ci3D5ATOPR!s5$Di3E1D!s1$Ei3F2WG!sr$Fi3G2W!t2$3G!t^'1!#Ut;H2DJ!sR$H!sREI2W!#Ub$I!sREJ4Hres!sT$J!vgBKi3K2H!}u$3Ki3L2WM!s2$Li3M2MU!s2$Mi3N2S!y@%Ni3O2G!tX%O!x?EP2A!sR%P!sREQ2G!y?%!%gyD3R2CX!sR$!%gyD3S2WF!sR$S!sRET1!v%%Ti3U2m'!s2$!u{$2Ai3V2s!}7%Vo").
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
  wr_at (run_segments psegs rc_inp rc_sp rc_mb) m a n -> 0 <= n -> (a + n <= 0x10000 \/ 0x94000 <= a) ->
  exists bs, length bs = Z.to_nat n /\ bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m a bs.
Proof.
  intros m a n (A0 & An & W) Hn Himg.
  assert (G : forall i, 0 <= i < n -> exists b, mrd (run_segments psegs rc_inp rc_sp rc_mb) m (wa (a + i)) = Some b).
  { intros i Hi. specialize (W i Hi). rewrite run_ref_wview_overlay in W by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa (a + i))) as [b|] eqn:Em;
      [exists b; apply run_mrd_overlay_some; exact Em | exfalso; apply W; reflexivity]. }
  (* [comment removed for export] *)
  assert (REC : forall k, (k <= Z.to_nat n)%nat -> exists bs, length bs = k /\ bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m (a + (n - Z.of_nat k)) bs).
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
