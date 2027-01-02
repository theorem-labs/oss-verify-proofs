(* [comment removed for export] *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Image.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require F_malloc_entry.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocNat.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W1.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W9.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM03.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM05.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_I.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM04.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_Bpres.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM10.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM09.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require F_am_P.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MM02 () := KReplay.lz_vm "#$scI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG1C=9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW6M!s>$4MM029ASlot_M5P7CANSEC14NEST9szc_rangeC!vA78eq_ind_rI9!tptSpec!tp&7cellval00C!t6~oc9cell_read!t6~loc:get_shadow!xI~!xIB6nt_stW!xF29Datatypes3fst!|D>N!|%>3sub!|a82ex!|{:2eq00K!y\~!y\-1C;!w;~c4MM159!s2%Rep<ticks_ok_wr8K!w4;4prod01!vq=add!wq=snd!#3OF2!t,=mul!#4|?3!sa=div!vo~!vo58!vo'!}[~loc3wr8!uk<6shiftr!sF<4land!sdB!w7A1C<!~x~!~x;>!zk+same2!w$~loc8put_meta!t5~loc<m_set_maplen!t9~loc<ge!uH%_recK!#5>:1I35stdpp4gma!s'%00C4!s:%7n!xy%1N6eq_decC!sS&9countable;N_!s2+!#<g~oc6!#:C$!#<f~!xw$s!#;T&!uD~oc6s_tick!}M=!w7%!#:>16Specif7sumbool00!#A@73not!#5y<lor!x|:x01!uk~loc4UNIT!#@]~oc:size_class!t7~loc2IB!#Bw~!#Bw&tride!#In=t!#=\<list01I4!sb&9micromega:ZM!s1';!sw%!u3$!#AD3!sr30K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!sI22!sIE!t7F5!u,D3Op2!spG4K!v_A1!wF<8B!v8&C!zU@CZ!sT$Checker_sou!w{?!#5a$K!sFA1!t@A=!t@0C!zk<4find!#6t76!#Q6$!#Aa~!#Aa;G!#P;'_wr8_same_land!u>69SatDivModCZ_div_nonneg!s,&!#3p;7div_mo!#Dv=modulo!sF<=mod_pos_bou!#Ee=!sM$neg!sM25!u2$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#;;74True!#;=v3Lib9LiaTuning9zify_done!{+<:comparison!#R+=7!sL%e!#6-E8!sJF7!|C<6option!#4%7!sl3!#3_I3!#Ss75False00!|F~!|F=D!|F1other'!#:f?1!v-F3!uB~!uB=?!#F5$_!#L7~!#L7+9zero_hdrs!~p=to_nat!v'~!v'=Bzh_!xJ,!xF$!tv=of!tv$!xG5;ZifyClasses7rew_iff!#H#<max!sjB9and_morph!sOB6eq!t:$!sLA5mkrel!#d;8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#5X;3nat!#CA7!t6+@!wp%_!yo%_eq!wS<8max_sp!#MW3!#LY%or!#>n>list!#5O7!#G_:3!#5WC5Psatz06!sOK2K!vD@!sEB1!t5K4!#Cr=3Pol!sp8!u|;2!tDK5!sOK3!tmC2!sGC!w`L7!u_N1!#jG~!#jGFT!#q;~!#q;Blot_geom!#V%~oc4optr!t1~loc5m_mem!#A8C!#Xb~loc4aptrI!tSC0!#_B~oc6reg!t5$!#`o&4base6lookupC!#aX-;gmap_!s?&!#?H~c9s_!td%s!ur~loc5rkind!#b5~!w$%_kindK!uA~!uA+3!uA~loc;round_up_pg!}X~!uF$_len!#UO<prod!|%~!|%$4ghdr!|#,9decidable;prod_!#j6%!#jO2Z!#jO;>!s]$!s5+!#jp5Z!sD-!uQ~oc8s_groups!#v1~!#v139meta_slot!x#~loc4meta!#}^~!t3,!#8q~loc7r_cell!#N$,N!#Fl'Nat1N2lt!#>P~!#>P@8ntT_proj!x=~loc4area!#7L~!w0$s_area!#mQ~loc:s_next_ri!$1R~!t7%reserved!|z~!|z$ctx!wc~!wc$5s_ctx!xo~!xo%slots!#ac73and!$1#~!$1#&1<!s2%Kit_ABD!#6-'!#fV$!z_%!#C-/decide!s:0:!s:%_!#Uw:9False_ind!#3@~!#3@@7ntT_rec!#Tt;4of_N!u587iff_sym!sa34Znat3N2Z7inj!#ZM6!sG+9is!#ij&!#O`4!#jC/mod!#jC1!vP~!vPBX_mod16!#bcE6!tt~!ttB?ntT!#:P$!#_`%!tX~!tXA:nt_written!#hrH5I:!tz~c!#A<%_fp7!~/$ok00!v<~!v<B<nt_tail_hyps!wk~!wkEF!$$w&!#6Z~!tS$1!tS'4P@mask_upto!$J4$'!#R-~oc9!t=+!#gi<pow!uy~!uy58smg_proj!tD~!tD&3!tD&W148st_model!w7~loc9hdr_havoc!#;t0insert!s:'8fin_maps:map_!sB14gmapBgmap_partial_alterK!#Q$~!#Q$%1!#C8~oc8brkstate!#C<~lloc5c_br!$F]~loc3!#DF~!s>$>c_mmap!#TH$e!#bw~loc@c_free!$B[$headK!#:3~!#:361!#44~!#4436sm_rec!#9x~!#9xErec_mt!#NO~oc:m_last_idx!#8S;>pow_po!#Et&I!$-5<!$+U<:pow!sf&!#p0=!$74%7!$Nz=N!#r4L!$5w+!#H9'div:!#Gf$mul!$E%<8mul_comm!z4~!z45>smg!#^>%_invK!#xw:1!s@<2!zp~!zpBB!#H1&!$$o$zero!t[~!t[BCntF!$&L3!x{:div!x{A2gt!#HyH6!$5;<add_0_l!sG=mul_0_r!z-~!z-59smg_slot!$N385proj!#6v~!#6v4=smg_!#V\'!#YO~oc7m_avail!t4~!t4%free!#_=~!#7l$free!#kg~!#kg%m!$[0~!$[0';m_sizeclass".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module ASlot_M4.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_entry. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. Import MM12.F_mm_syscalls.
Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. Import MM14. Import MM14.MallocKit_A2. Import MM08. Import MM08.AllocSlot_iface. Import MM08.F_malloc_join. Import MM12. Import MM12.Malloc_iface. Import MM08.F_malloc_bigw. Import MM07. Import MM07.F_malloc_big.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_AS. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W9. Import MM08.ASlot_W10. Import MM01. Import MM01.ASlot_W11. Import MM03. Import MM03.ASlot_W14. Import MM05. Import MM05.ASlot_W15. Import MM01.ASlot_W16. Import MM01.ASlot_W17. Import MM06. Import MM06.ASlot_W18. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_I. Import MM01.ASlot_M0. Import MM01.ASlot_M2. Import MM01.ASlot_M3. Import MM01.ASlot_M4P.
Import MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Section MMEQ.
Context {R : Type}.
Variables (sc req : Z) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R).

Definition mm_after (st2 : mstate) (m : aptr) (c nd : Z) : Z -> Malloc.M R :=
  let size := UNIT * size_class sc in
  let st1 := step_seq (account_bounce sc st2) in
  fun r =>
        if negb (mmap_answer_ok (s_atop st1) (live_ranges st1) nd r) then bad_answer bail else
        if is_err r then free_meta m st1 (fun st2 => as_kq sc k bail st2 None) bail
        else
          let '(st2, rid) := new_region RKGroup r nd st1 in
          let st3 := upd_meta m (m_set_maplen (Z.shiftr nd 12)) st2 in
          let st4 := upd_ctx (fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c) st3 in
          let ai := (4096 - UNIT) / size - 1 in
          let ai := if c - 1 <? ai then c - 1 else ai in
          let ai := if ai <? 0 then 0 else ai in
          ag_tail full_lay st4 sc m (rid, 0) c ai (as_kq sc k bail).

Lemma ag_mmap_eq st2 m cnt :
  ag_mmap sc req k bail st2 m cnt =
  (let '(c, nd) := mm_final (UNIT * size_class sc) req (mm_usage1 (step_seq (account_bounce sc st2)) sc (usage st2 sc))
                              (mm_cnt_red sc (UNIT * size_class sc) cnt (mm_usage1 (step_seq (account_bounce sc st2)) sc (usage st2 sc)) (is_bouncing sc st2))
                              (is_bouncing sc st2) in
   SVis (EMmap 0 nd PROT_RW (MAP_PRIVATE + MAP_ANON)) (mm_after st2 m c nd)).
Proof. reflexivity. Qed.
End MMEQ.

Section TAILEQ.
Context {R : Type}.
Variables (sc : Z) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R).
Lemma ag_tail_kq_eq stT mm p c ai :
  m_next (get_meta_rec stT mm) = None -> m_prev (get_meta_rec stT mm) = None -> active stT sc = None ->
  ag_tail full_lay stT sc mm p c ai (as_kq sc k bail) = k (st_model stT sc c ai mm p) 0.
Proof.
  intros HN HP HA. unfold ag_tail, as_kq. cbv zeta. cbn [lh_hdr full_lay].
  rewrite as_queue_eq.
  2:{ unfold upd_meta, add_slots. rewrite get_meta_rec_put_same. cbn [m_next m_set_avail].
      rewrite rec_set_slots, rec_put_group, get_meta_rec_put_same. cbn [m_next m_prev m_set_sizeclass m_set_freeable m_set_last_idx m_set_mem m_set_freed m_set_avail].
      rewrite rec_set_usage, rec_hdr_havoc. exact HN. }
  2:{ unfold upd_meta, add_slots. rewrite get_meta_rec_put_same. cbn [m_prev m_set_avail].
      rewrite rec_set_slots, rec_put_group, get_meta_rec_put_same. cbn [m_next m_prev m_set_sizeclass m_set_freeable m_set_last_idx m_set_mem m_set_freed m_set_avail].
      rewrite rec_set_usage, rec_hdr_havoc. exact HP. }
  unfold as_queue_st. cbn [get_head].
  match goal with |- context [active ?X sc] => replace (active X sc) with (active stT sc) by reflexivity end.
  rewrite HA. unfold as_fm_single, st_model. cbn [set_head]. reflexivity.
Qed.
End TAILEQ.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma mm_cnt_red_range sc size cnt u1 nos : 1 <= cnt <= 32 -> 1 <= mm_cnt_red sc size cnt u1 nos <= 32.
Proof.
  intros H. unfold mm_cnt_red.
  destruct (_ && _); [|lia]. destruct (_ && _); [lia|]. destruct (_ && _); [lia|]. destruct (_ && _); [lia|]. destruct (_ && _); lia.
Qed.

Lemma round_up_pg_props x : 0 <= x -> x <= round_up_pg x < x + 4096 /\ round_up_pg x mod 4096 = 0.
Proof.
  intros Hx. unfold round_up_pg. change (PGSZ - 1) with (Z.ones 12). rewrite Z.land_ones by lia. change (2 ^ 12) with 4096.
  Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Lemma mm_final_props size req u1 cnt nos c nd :
  1 <= cnt <= 32 -> 16 <= size -> 0 <= req -> req + 4 <= size ->
  mm_final size req u1 cnt nos = (c, nd) ->
  1 <= c <= cnt /\ nd mod 4096 = 0 /\ req + 20 <= nd
  /\ (c = 1 /\ nd = round_up_pg (req + 20) \/ size * c + 16 <= nd /\ nd = round_up_pg (size * c + 16)).
Proof.
  intros HC HS HR HF E. unfold mm_final, mm_small in E. cbv zeta in E.
  pose proof (round_up_pg_props (req + 20) ltac:(lia)) as [R1 R2].
  pose proof (round_up_pg_props (size * cnt + 16) ltac:(nia)) as [N1 N2].
  change (req + IB + UNIT) with (req + 4 + 16) in E. replace (req + 4 + 16) with (req + 20) in E by lia.
  change (size * cnt + UNIT) with (size * cnt + 16) in E.
  destruct (negb nos && (cnt <=? 7)).
  - destruct (Z.ltb_spec (round_up_pg (req + 20)) (size + UNIT)) as [L|G]; cbn [orb] in E.
    + inversion E; subst. unfold UNIT in L. split; [lia|]. split; [lia|]. split; [lia|]. left; auto.
    + destruct ((4 * PGSZ <=? round_up_pg (req + 20)) && (u1 <? 2 * cnt)).
      * inversion E; subst. unfold UNIT in G. split; [lia|]. split; [lia|]. split; [lia|]. left; auto.
      * inversion E; subst. split; [lia|]. split; [lia|]. split; [nia|]. right; split; [nia| reflexivity].
  - inversion E; subst. split; [lia|]. split; [lia|]. split; [nia|]. right; split; [nia| reflexivity].
Qed.

(* [comment removed for export] *)
Lemma pos_iter_slots (m p : aptr) (stride : Z) : forall n tb,
  0 < stride ->
  let F := fun acc : Z * gmap aptr (aptr * Z) => let (i, t) := acc in (i + 1, <[aadd p (UNIT + stride * i) := (m, i)]> t) in
  fst (Pos.iter F (0, tb) n) = Z.pos n
  /\ (snd (Pos.iter F (0, tb) n)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (snd (Pos.iter F (0, tb) n)) !! q <> None -> tb !! q <> None \/ exists i, 0 <= i < Z.pos n /\ q = aadd p (UNIT + stride * i)).
Proof.
  intros n tb HS F. induction n as [|n IH] using Pos.peano_ind.
  - cbn [Pos.iter]. unfold F. rewrite Z.mul_0_r, Z.add_0_r. split; [reflexivity|]. split; [apply lookup_insert_eq|].
    intros q Hq. destruct (decide (q = aadd p UNIT)) as [->|NE]; [right; exists 0; rewrite Z.mul_0_r, Z.add_0_r; split; [lia| reflexivity]|].
    left. rewrite lookup_insert_ne in Hq by congruence. exact Hq.
  - rewrite Pos.iter_succ. destruct IH as (I1 & I2 & I3). fold F. destruct (Pos.iter F (0, tb) n) as [i t] eqn:EP. cbn [fst snd] in I1, I2, I3 |- *.
    unfold F at 1. unfold F at 1. unfold F at 1. cbn [fst snd]. subst i.
    split; [lia|]. split.
    + rewrite lookup_insert_ne; [exact I2|]. unfold aadd. intros E. apply (f_equal snd) in E. cbn in E. unfold UNIT in E. nia.
    + intros q Hq. destruct (decide (q = aadd p (UNIT + stride * Z.pos n))) as [->|NE].
      * right. exists (Z.pos n). split; [lia| reflexivity].
      * rewrite lookup_insert_ne in Hq by congruence. destruct (I3 q Hq) as [X|(i & Hi & ->)]; [left; exact X| right; exists i; split; [lia| reflexivity]].
Qed.

Lemma add_slots_first m p stride c st : 1 <= c -> 0 < stride ->
  (s_slots (add_slots m p stride c st)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (s_slots (add_slots m p stride c st)) !! q <> None -> (s_slots st) !! q <> None \/ exists i, 0 <= i < c /\ q = aadd p (UNIT + stride * i)).
Proof.
  intros Hc HS. unfold add_slots. cbn [s_slots set_slots].
  destruct c as [|n|n]; [lia| |lia]. cbn [Z.iter].
  destruct (pos_iter_slots m p stride n (s_slots st) HS) as (_ & A & B). split; [exact A| exact B].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition lowW (iv : Z * Z) : Prop :=
  0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= 0x19000 \/ 0x1b000 <= fst iv \/ (CTX <= fst iv /\ snd iv <= CTX + 928)).

Definition metaW (st : mstate) (iv : Z * Z) : Prop :=
  (exists q, meta_slot st q /\ fst iv = conc st q /\ snd iv = conc st q + 40) \/ iv = (CTX + 16, CTX + 24).

Lemma failW_shape st mt :
  meta_slot st mt ->
  (forall h, c_free_meta_head (ctx st) = Some h -> meta_slot st h /\ forall p, m_prev (get_meta_rec st h) = Some p -> meta_slot st p) ->
  Forall (metaW st) (failW st mt).
Proof.
  intros MS FL. unfold failW.
  constructor; [left; exists mt; auto|].
  constructor; [right; reflexivity|].
  destruct (c_free_meta_head (ctx st)) as [h|] eqn:FH; [|constructor].
  destruct (FL h eq_refl) as [MSh FP].
  constructor; [left; exists h; auto|].
  destruct (m_prev (get_meta_rec st h)) as [p|] eqn:HP; [|constructor].
  constructor; [left; exists p; auto| constructor].
Qed.

Lemma lowW_disjoint W a n : Forall lowW W -> ATOP <= a -> disjoint_from W a n.
Proof. intros FW Ha. eapply Forall_disjoint_from; [exact FW|]. intros lo hi (H1 & H2 & H3). cbn in *. lia. Qed.

Lemma lowW_disjoint_img W a n : Forall lowW W -> 0x19000 <= a -> a + n <= 0x1b000 -> (a + n <= CTX \/ CTX + 928 <= a) -> disjoint_from W a n.
Proof. intros FW H1 H2 H3. eapply Forall_disjoint_from; [exact FW|]. intros lo hi (X1 & X2 & X3). cbn in *. atop_facts. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma stS_shape sc st2 : exists f, step_seq (account_bounce sc st2) = upd_ctx f st2
  /\ forall c, c_active (f c) = c_active c /\ c_usage (f c) = c_usage c /\ c_brk (f c) = c_brk c
     /\ c_mmap_counter (f c) = c_mmap_counter c /\ c_free_meta_head (f c) = c_free_meta_head c
     /\ c_avail_meta (f c) = c_avail_meta c /\ c_secret (f c) = c_secret c /\ c_init_done (f c) = c_init_done c
     /\ c_avail_meta_count (f c) = c_avail_meta_count c /\ c_avail_meta_area_count (f c) = c_avail_meta_area_count c
     /\ c_meta_alloc_shift (f c) = c_meta_alloc_shift c /\ c_meta_area_head (f c) = c_meta_area_head c
     /\ c_meta_area_tail (f c) = c_meta_area_tail c /\ c_avail_meta_areas (f c) = c_avail_meta_areas c.
Proof.
  assert (AB : exists g, account_bounce sc st2 = upd_ctx g st2 /\ forall c, g c = c \/ exists v, g c = set_bounces_map (<[sc - 7 := v]> (c_bounces c)) c).
  { unfold account_bounce, set_bounce.
    destruct (sc_in_seq_range sc); [| exists (fun c => c); split; [destruct st2; reflexivity| intros; left; reflexivity]].
    destruct (negb _ && _); [| exists (fun c => c); split; [destruct st2; reflexivity| intros; left; reflexivity]].
    destruct (_ <? 100); (eexists; split; [reflexivity| intros c; right; eexists; reflexivity]). }
  destruct AB as (g & EG & HG).
  rewrite step_seq_eq. rewrite EG.
  destruct (c_seq (ctx (upd_ctx g st2)) =? 255).
  - exists (fun c => set_seq 1 (set_unmap_seq_map ∅ (g c))). split; [destruct st2; reflexivity|].
    intros c. destruct (HG c) as [E|[v E]]; rewrite E; repeat split; reflexivity.
  - exists (fun c => set_seq (c_seq (g c) + 1) (g c)). split; [destruct st2; reflexivity|].
    intros c. destruct (HG c) as [E|[v E]]; rewrite E; repeat split; reflexivity.
Qed.

Section LEVEL.
Context {R : Type}.
Variables (f : nat) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (st0 st : mstate) (LB : list block) (lo sc req : Z) (errv : word).
Hypothesis AR : AREACH st0 LB.
Hypothesis IS : IST st0 st.
Hypothesis ER : ENTRY_REL st0 st.
Hypothesis AC : ALLC st.
Hypothesis SC : 0 <= sc < 48.
Hypothesis RQ : 0 <= req < 2^32.
Hypothesis FIT : req + 4 <= 16 * size_class sc.
Hypothesis TK : ticks_ok st.
Hypothesis UA : unk_agree st o m.
Hypothesis BL : brk_link_ps st s.
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - AS_STACK (S f).
Hypothesis GP : gp = Z_to_bv 64 AGP.
Hypothesis TP : tp = Z_to_bv 64 0x1a668.
Hypothesis A0 : a0 = Z_to_bv 64 sc.
Hypothesis A1 : a1 = Z_to_bv 64 req.
Let F0 : ISTF st LB := MallocFacts_inv4.ist_facts_proof st0 LB st AR IS.

Variable am_pre : mstate -> Prop.
Hypothesis AMP : AMP_AS am_pre.

Lemma errno_lit4 : errno_addr tp = 107972.
Proof. rewrite TP. rewrite unsigned_lit by lia. reflexivity. Qed.
End LEVEL.


End CANSEC1.
End ASlot_M4.

Module ASlot_M5P.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. Import MM14. Import MM14.MallocKit_A2. Import MM07. Import MM07.F_malloc_big.
Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W9. Import MM04. Import MM04.ASlot_W13. Import MM03. Import MM03.ASlot_W14. Import MM01. Import MM01.ASlot_M4P.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma wr8_proj q v st :
  s_regions (wr8 q v st) = s_regions st /\ s_groups (wr8 q v st) = s_groups st /\ s_areas (wr8 q v st) = s_areas st
  /\ s_tick (wr8 q v st) = s_tick st /\ s_next_rid (wr8 q v st) = s_next_rid st /\ s_reserved (wr8 q v st) = s_reserved st
  /\ s_ctx (wr8 q v st) = s_ctx st /\ s_slots (wr8 q v st) = s_slots st /\ s_metas (wr8 q v st) = s_metas st.
Proof. repeat split; reflexivity. Qed.

Lemma cells_wr8_other st q v o : o <> snd q ->
  (r_cells (get_shadow (wr8 q v st) (fst q))) !! o = (r_cells (get_shadow st (fst q))) !! o.
Proof. intros NE. rewrite get_shadow_wr8_same. cbn [r_cells]. rewrite lookup_insert_ne by congruence. reflexivity. Qed.

Lemma cells_wr8_same st q v :
  (r_cells (get_shadow (wr8 q v st) (fst q))) !! (snd q) = Some (Z.land v 255, s_tick st).
Proof. rewrite get_shadow_wr8_same. cbn [r_cells]. apply lookup_insert_eq. Qed.

Lemma hav_wr8 st q v : r_hav (get_shadow (wr8 q v st) (fst q)) = r_hav (get_shadow st (fst q))
  /\ r_havp (get_shadow (wr8 q v st) (fst q)) = r_havp (get_shadow st (fst q)).
Proof. rewrite get_shadow_wr8_same. split; reflexivity. Qed.

Lemma cells_wr8_other' st rid off v o : o <> off ->
  (r_cells (get_shadow (wr8 (rid, off) v st) rid)) !! o = (r_cells (get_shadow st rid)) !! o.
Proof. intros NE. exact (cells_wr8_other st (rid, off) v o NE). Qed.

Lemma hav_wr8_any st q v rid : r_hav (get_shadow (wr8 q v st) rid) = r_hav (get_shadow st rid).
Proof. destruct (N.eq_dec rid (fst q)) as [->|NE]; [apply (proj1 (hav_wr8 st q v))| rewrite get_shadow_wr8_other by exact NE; reflexivity]. Qed.

Lemma havp_wr8_any st q v rid : r_havp (get_shadow (wr8 q v st) rid) = r_havp (get_shadow st rid).
Proof. destruct (N.eq_dec rid (fst q)) as [->|NE]; [apply (proj2 (hav_wr8 st q v))| rewrite get_shadow_wr8_other by exact NE; reflexivity]. Qed.

Lemma shadow_put_meta st m r rid : get_shadow (put_meta m r st) rid = get_shadow st rid.
Proof. reflexivity. Qed.

Lemma cell_read_wr8_other' st rid off v o : o <> off ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) o = cell_read (get_shadow st rid) o.
Proof. intros NE. exact (cell_read_wr8_other st (rid, off) v o NE). Qed.

Lemma cell_read_wr8_same' st rid off v : ticks_ok st -> 0 <= v < 256 ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) off = Known v.
Proof. intros TK Hv. exact (cell_read_wr8_same st (rid, off) v TK Hv). Qed.

Lemma cell_read_wr8_same_land st rid off v : ticks_ok st ->
  cell_read (get_shadow (wr8 (rid, off) v st) rid) off = Known (Z.land v 255).
Proof.
  intros TK. replace (wr8 (rid, off) v st) with (wr8 (rid, off) (Z.land v 255) st).
  - apply cell_read_wr8_same'; [exact TK|]. pose proof (Z.land_nonneg v 255). split; [lia|].
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
  - unfold wr8. cbn [fst snd]. rewrite <- Z.land_assoc. change (Z.land 255 255) with 255. reflexivity.
Qed.

Lemma ticks_ok_same2 st st1 : s_shadow st1 = s_shadow st -> s_tick st1 = s_tick st -> ticks_ok st -> ticks_ok st1.
Proof. intros HS HT [T1 T2]. split; rewrite HS, HT; assumption. Qed.

Section ZH.
Variables (p : aptr) (s : Z).

Lemma zh_proj : forall k i st,
  let st' := zero_hdrs p s i k st in
  s_regions st' = s_regions st /\ s_groups st' = s_groups st /\ s_areas st' = s_areas st
  /\ s_tick st' = s_tick st /\ s_next_rid st' = s_next_rid st /\ s_reserved st' = s_reserved st
  /\ s_ctx st' = s_ctx st /\ s_slots st' = s_slots st /\ s_metas st' = s_metas st.
Proof.
  induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [repeat split; reflexivity|].
  destruct (IH (i + 1) (wr8 (aadd p (UNIT + i * s - 4)) 0 st)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9. repeat split; reflexivity.
Qed.

Lemma zh_shadow_other q : q <> fst p -> forall k i st, get_shadow (zero_hdrs p s i k st) q = get_shadow st q.
Proof.
  intros NE. induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|].
  rewrite IH. apply get_shadow_wr8_other. exact NE.
Qed.

Lemma zh_hav : forall k i st,
  r_hav (get_shadow (zero_hdrs p s i k st) (fst p)) = r_hav (get_shadow st (fst p))
  /\ r_havp (get_shadow (zero_hdrs p s i k st) (fst p)) = r_havp (get_shadow st (fst p)).
Proof.
  induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [split; reflexivity|].
  destruct (IH (i + 1) (wr8 (aadd p (UNIT + i * s - 4)) 0 st)) as [A B]. rewrite A, B.
  pose proof (hav_wr8 st (aadd p (UNIT + i * s - 4)) 0) as [C D]. cbn [fst aadd] in C, D. rewrite C, D. split; reflexivity.
Qed.

Lemma zh_cells_other o : forall k i st,
  (forall j, i <= j < i + Z.of_nat k -> o <> snd p + UNIT + j * s - 4) ->
  (r_cells (get_shadow (zero_hdrs p s i k st) (fst p))) !! o = (r_cells (get_shadow st (fst p))) !! o.
Proof.
  induction k as [|k IH]; intros i st Ho; cbn [zero_hdrs]; [reflexivity|].
  rewrite IH by (intros j Hj; apply Ho; lia).
  pose proof (cells_wr8_other st (aadd p (UNIT + i * s - 4)) 0 o) as C. cbn [fst snd aadd] in C. apply C. specialize (Ho i ltac:(lia)). lia.
Qed.

Lemma zh_cells_at : 0 < s -> forall k i st j, i <= j < i + Z.of_nat k ->
  (r_cells (get_shadow (zero_hdrs p s i k st) (fst p))) !! (snd p + UNIT + j * s - 4) = Some (0, s_tick st).
Proof.
  intros HS. induction k as [|k IH]; intros i st j Hj; cbn [zero_hdrs]; [lia|].
  destruct (Z.eq_dec j i) as [->|NE].
  - rewrite zh_cells_other by (intros j' Hj'; nia).
    pose proof (cells_wr8_same st (aadd p (UNIT + i * s - 4)) 0) as C. cbn [fst snd aadd] in C.
    replace (snd p + UNIT + i * s - 4) with (snd p + (UNIT + i * s - 4)) by lia. rewrite C. reflexivity.
  - rewrite (IH (i + 1) _ j) by lia. reflexivity.
Qed.

Lemma zh_cell_read_other o : forall k i st,
  (forall j, i <= j < i + Z.of_nat k -> o <> snd p + UNIT + j * s - 4) ->
  cell_read (get_shadow (zero_hdrs p s i k st) (fst p)) o = cell_read (get_shadow st (fst p)) o.
Proof.
  intros k i st Ho. unfold cell_read. rewrite (zh_cells_other o k i st Ho).
  destruct (zh_hav k i st) as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma zh_ticks_ok : forall k i st, ticks_ok st -> ticks_ok (zero_hdrs p s i k st).
Proof. induction k as [|k IH]; intros i st TK; cbn [zero_hdrs]; [exact TK|]. apply IH. apply ticks_ok_wr8. exact TK. Qed.

Lemma zh_cell_read_at : 0 < s -> forall k i st j, ticks_ok st -> i <= j < i + Z.of_nat k ->
  cell_read (get_shadow (zero_hdrs p s i k st) (fst p)) (snd p + UNIT + j * s - 4) = Known 0.
Proof.
  intros HS. induction k as [|k IH]; intros i st j TK Hj; cbn [zero_hdrs]; [lia|].
  destruct (Z.eq_dec j i) as [->|NE].
  - rewrite zh_cell_read_other by (intros j' Hj'; nia).
    pose proof (cell_read_wr8_same st (aadd p (UNIT + i * s - 4)) 0 TK ltac:(lia)) as C. cbn [fst snd aadd] in C.
    replace (snd p + UNIT + i * s - 4) with (snd p + (UNIT + i * s - 4)) by lia. exact C.
  - apply IH; [apply ticks_ok_wr8; exact TK| lia].
Qed.
End ZH.

(* [comment removed for export] *)
Lemma existsb_filter_gt12 (l : list (Z * N)) (f : Z * N -> bool) :
  (forall ch, f ch = true -> 12 < fst ch) ->
  existsb f (filter (fun ch : Z * N => Is_true (12 <? fst ch)) l) = existsb f l.
Proof.
  intros Hf. induction l as [|ch l IH]; [reflexivity|].
  rewrite filter_cons. destruct (decide _) as [D|D]; cbn [existsb]; rewrite IH; [reflexivity|].
  destruct (f ch) eqn:E; [|reflexivity]. exfalso. apply D. apply Is_true_true_2. apply Z.ltb_lt. exact (Hf ch E).
Qed.

Lemma stale_hav_add_ge hl bb T t : 12 <= bb -> stale (hav_add 12 T hl) bb t = stale hl bb t.
Proof.
  intros Hb. unfold hav_add, stale. cbn [existsb fst snd].
  replace (bb <? 12) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb orb].
  apply existsb_filter_gt12. intros [cov t'] H. cbn in H |- *. apply andb_prop in H. destruct H as [H _]. apply Z.ltb_lt in H. lia.
Qed.

Lemma cell_read_hdr_havoc_other st b o :
  snd b mod 16 = 0 -> ~ (snd b <= o < snd b + 12) ->
  cell_read (get_shadow (hdr_havoc b st) (fst b)) o = cell_read (get_shadow st (fst b)) o.
Proof.
  intros B16 Ho. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id].
  unfold cell_read. cbn [r_cells r_hav r_havp].
  destruct (Z.eq_dec (o / 16) (snd b / 16)) as [E|NE].
  - rewrite E, lookup_insert_eq. cbn [default from_option id].
    assert (HM : 12 <= o mod 16) by (Z.div_mod_to_equations; lia).
    fold (get_shadow st (fst b)).
    destruct (r_cells (get_shadow st (fst b)) !! o) as [[v t]|]; rewrite stale_hav_add_ge by exact HM; reflexivity.
  - rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma hav_hdr_havoc_other st b u : u <> snd b / 16 ->
  (r_hav (get_shadow (hdr_havoc b st) (fst b))) !! u = (r_hav (get_shadow st (fst b))) !! u.
Proof.
  intros NE. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id r_hav]. rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma cells_hdr_havoc st b : r_cells (get_shadow (hdr_havoc b st) (fst b)) = r_cells (get_shadow st (fst b))
  /\ r_havp (get_shadow (hdr_havoc b st) (fst b)) = r_havp (get_shadow st (fst b)).
Proof.
  unfold hdr_havoc, upd_shadow. split; rewrite (get_shadow_unfold (set_shadow _ _)); cbn [s_shadow set_shadow]; rewrite lookup_insert_eq; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section NEST.
Variables (st3 : mstate) (g b : aptr) (r : region) (idx jn sc cnt : Z) (mm : aptr).
Let strideg := get_stride (get_meta_rec st3 g).
Let szc := size_class sc.
Let X := snd b + (16 + strideg * idx).
Let p : aptr := (fst b, X).
Let N := UNIT * size_class jn - IB.

Definition nt_stW : mstate :=
  wr8 (fst b, snd b + (16 + strideg * idx) + -3) (Z.lor (Z.land idx 31) 192)
      (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)).
Definition nt_stT : mstate := zero_hdrs p (16 * szc) 0 (Z.to_nat (cnt + 1)) nt_stW.

Hypothesis SC : 0 <= sc < 48.
Hypothesis J : 0 <= jn < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis SO : slot_ok st3 g b r idx N.
Hypothesis STR : strideg = UNIT * size_class jn.
Hypothesis FITN : 16 * szc * cnt + 16 <= UNIT * size_class jn.
Hypothesis G0 : get_meta_rec st3 mm = meta0.
Hypothesis MSmm : meta_slot st3 mm.
Hypothesis TK3 : ticks_ok st3.
Hypothesis FRESH3 : forall o v t, X <= o < X + strideg - 4 ->
  (r_cells (get_shadow st3 (fst b))) !! o = Some (v, t) -> (t < s_tick st3)%N.

Lemma pp_eq : pp st3 g b idx = p.
Proof. reflexivity. Qed.

Lemma szc_range : 1 <= szc <= 8191.
Proof. unfold szc. apply size_class_range. exact SC. Qed.

Lemma nest_model_eq :
  upd_meta mm (m_set_maplen 0) (nest_layout st3 g idx jn (UNIT * size_class sc) cnt) = nt_stT.
Proof.
  unfold nest_layout. destruct (enf0_st_eq st3 g b r idx jn STR SO) as [E1 E2].
  rewrite (surjective_pairing (enframe_at st3 g idx (UNIT * size_class jn - IB) 0)), E1, E2.
  unfold upd_meta. rewrite rec_zero_hdrs.
  change (get_meta_rec (wr8 _ _ (enf0_st st3 g b idx)) mm) with (get_meta_rec st3 mm).
  rewrite put_meta_zero_hdrs_comm, put_meta_wr8_comm.
  unfold nt_stT, nt_stW, p, X, strideg, szc, aadd, UNIT. cbn [fst snd]. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma ntW_proj :
  s_regions nt_stW = s_regions st3 /\ s_groups nt_stW = s_groups st3 /\ s_areas nt_stW = s_areas st3
  /\ s_tick nt_stW = s_tick st3 /\ s_next_rid nt_stW = s_next_rid st3 /\ s_reserved nt_stW = s_reserved st3
  /\ s_ctx nt_stW = s_ctx st3 /\ s_slots nt_stW = s_slots st3.
Proof. repeat split; reflexivity. Qed.

Lemma ntT_proj :
  s_regions nt_stT = s_regions st3 /\ s_groups nt_stT = s_groups st3 /\ s_areas nt_stT = s_areas st3
  /\ s_tick nt_stT = s_tick st3 /\ s_next_rid nt_stT = s_next_rid st3 /\ s_reserved nt_stT = s_reserved st3
  /\ s_ctx nt_stT = s_ctx st3 /\ s_slots nt_stT = s_slots st3.
Proof.
  unfold nt_stT. destruct (zh_proj p (16 * szc) (Z.to_nat (cnt + 1)) 0 nt_stW) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
  rewrite A1, A2, A3, A4, A5, A6, A7, A8. exact ntW_proj.
Qed.

Lemma ntT_rec q : get_meta_rec nt_stT q = if decide (q = mm) then mkMeta None None None 0 0 0 0 0 0 else get_meta_rec st3 q.
Proof.
  unfold nt_stT. rewrite rec_zero_hdrs. unfold nt_stW.
  change (get_meta_rec (wr8 _ _ (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx))) q)
    with (get_meta_rec (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)) q).
  destruct (decide (q = mm)) as [->|NE].
  - rewrite get_meta_rec_put_same, G0. reflexivity.
  - rewrite get_meta_rec_put_other by exact NE. reflexivity.
Qed.

Lemma ntT_active c : active nt_stT c = active st3 c.
Proof. unfold active, ctx. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). reflexivity. Qed.

Lemma ntT_usage i : usage nt_stT i = usage st3 i.
Proof. unfold usage, ctx. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). reflexivity. Qed.

Lemma ntT_ctx : ctx nt_stT = ctx st3.
Proof. unfold ctx. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ntT_proj))))))). Qed.

Lemma ntT_conc q : conc nt_stT q = conc st3 q.
Proof. unfold conc, get_region. rewrite (proj1 ntT_proj). reflexivity. Qed.

Lemma ntT_shadow_other q : q <> fst b -> get_shadow nt_stT q = get_shadow st3 q.
Proof.
  intros NE. unfold nt_stT. rewrite (zh_shadow_other p (16 * szc) q NE). unfold nt_stW.
  rewrite get_shadow_wr8_other by exact NE.
  change (get_shadow (put_meta mm (m_set_maplen 0 (get_meta_rec st3 mm)) (enf0_st st3 g b idx)) q) with (get_shadow (enf0_st st3 g b idx) q).
  unfold enf0_st, wr16. rewrite !get_shadow_wr8_other by exact NE. reflexivity.
Qed.

Lemma ntW_hav :
  r_hav (get_shadow nt_stW (fst b)) = r_hav (get_shadow st3 (fst b)) /\ r_havp (get_shadow nt_stW (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof.
  unfold nt_stW, enf0_st, wr16.
  split; repeat first [rewrite hav_wr8_any | rewrite havp_wr8_any | rewrite shadow_put_meta]; reflexivity.
Qed.

Lemma ntT_hav :
  r_hav (get_shadow nt_stT (fst b)) = r_hav (get_shadow st3 (fst b)) /\ r_havp (get_shadow nt_stT (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof.
  unfold nt_stT. destruct (zh_hav p (16 * szc) (Z.to_nat (cnt + 1)) 0 nt_stW) as [A B]. unfold p in A, B. cbn [fst] in A, B.
  rewrite A, B. exact ntW_hav.
Qed.

(* [comment removed for export] *)
Definition nt_written (o : Z) : Prop :=
  o = X - 3 \/ o = X - 2 \/ o = X - 1 \/ exists j, 0 <= j <= cnt /\ o = X + 12 + j * (16 * szc).

Lemma ntW_cells_other o : o <> X - 3 -> o <> X - 2 -> o <> X - 1 ->
  (r_cells (get_shadow nt_stW (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof.
  intros N3 N2 N1. unfold X in *. unfold nt_stW, enf0_st, wr16, aadd. cbn [fst snd]. fold strideg.
  rewrite cells_wr8_other' by lia. rewrite shadow_put_meta.
  rewrite !cells_wr8_other' by lia. reflexivity.
Qed.

Lemma ntW_cell_read_other o : o <> X - 3 -> o <> X - 2 -> o <> X - 1 ->
  cell_read (get_shadow nt_stW (fst b)) o = cell_read (get_shadow st3 (fst b)) o.
Proof.
  intros N3 N2 N1. unfold cell_read. rewrite (ntW_cells_other o N3 N2 N1). destruct ntW_hav as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma ntT_cells_other o : ~ nt_written o ->
  (r_cells (get_shadow nt_stT (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof.
  intros NW. unfold nt_stT. change (fst b) with (fst p) at 1.
  rewrite zh_cells_other.
  2:{ intros j Hj E. apply NW. right; right; right. exists j. split; [lia|]. unfold p, UNIT in E. cbn [snd] in E. lia. }
  unfold p. cbn [fst]. apply ntW_cells_other; intros E; apply NW; [left| right; left| right; right; left]; exact E.
Qed.

Lemma ntT_cell_read_other o : ~ nt_written o ->
  cell_read (get_shadow nt_stT (fst b)) o = cell_read (get_shadow st3 (fst b)) o.
Proof.
  intros NW. unfold cell_read. rewrite (ntT_cells_other o NW). destruct ntT_hav as [A B]. rewrite A, B. reflexivity.
Qed.

Lemma ntW_ticks_ok : ticks_ok nt_stW.
Proof.
  unfold nt_stW. apply ticks_ok_wr8.
  assert (TE : ticks_ok (enf0_st st3 g b idx)) by (unfold enf0_st, wr16; repeat apply ticks_ok_wr8; exact TK3).
  eapply ticks_ok_same2; [| | exact TE]; reflexivity.
Qed.

Lemma ntT_cell_read_zero j : 0 <= j <= cnt ->
  cell_read (get_shadow nt_stT (fst b)) (X + 12 + j * (16 * szc)) = Known 0.
Proof.
  intros Hj. pose proof szc_range as SZR. unfold nt_stT. change (fst b) with (fst p).
  replace (X + 12 + j * (16 * szc)) with (snd p + UNIT + j * (16 * szc) - 4) by (unfold p, UNIT; cbn; lia).
  apply zh_cell_read_at; [lia| exact ntW_ticks_ok| lia].
Qed.

Lemma ntT_cell_read_hdr k : 1 <= k <= 3 -> exists v, cell_read (get_shadow nt_stT (fst b)) (X - k) = Known v.
Proof.
  ltac2:(KReplay.run1z (kr_t_MM02 ()) [] "#$h&p%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g001ES13g001cS14O1f0O2Q12f0Q!s<$2HS15Q14O1O1S16O2O2S17g002mQ11Q12Q13!sE$p,3szcO2S18Q12!s4%!sB$5!s%F!t,&9O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO2O2g0051S1Eg005OS1Fg0077S1Gg008_S1Hg00:HS1Ig00<IS1Jg00<fS1KQ10p,1pO3S1LO2S1Mg00=DS1Np,1Xf!ue$OO2Q!sw$=aS1PQ10Q!vg$>;S1QQ1Ff1g00>US1Rf0O1O3i201vpB0120O2i211c!s3$1S1Sg00@=S1Tp,3st3g00B7S1UQ!tT$Q1JQ!t]'bO3S1Vg00BWS1WQ1Wg00C4S1X!sH1YQ1W!wm%CQS1ZQ!s%,!vo&[O1S1\O1S1]O1S1^g00D6S1_p,7stridegp,3idxO2!xG%`g00DSS1a!sk/bO2S1cO4S1dg00E1S1eQ1NQ1`!tL$YQ1^O2S1fO2S1g!s3&hp,3TK3O4g00ENS1ig00GDS1jQ1dQ!sD$st3O3S1kO1Q1TQ1kQ!u},V!s~$c!yo'O2S1lO4S1mg00HfS1nQ1h!sC$!uO$oO2S1pf0O4Q1iQ1jQ1mQ1pQ1kO3S1q!t,&q!t,4`Q1a!z9/rO2S1sO4S1t!v1%!sx/!s9&Q1qO3S1u!s{&uQ1t!wa%IFS1v!sJ'3Q!z|%wO2S1xg00Idg00JDS1y!{v'!vz,zO1S1{!wC%|!tA0Q1|Q1uO3S1}O1g00JbQ1}g00LfS1~p,2mmg00NMQ1yg00P8S20!vt%!sA$!sw$21Q1}O3S22g00QcS23g00R=Q1Kg00RQg00Rjg00SHS24!wp$ToQ1}O1O2Q23!sL%VV!s8&f0O5Q1iQ22!t[$X;S25f7Q16!}/$X[S26Q1QQ10!s;%3S27g00Y;S28Q27!sz%!sH'8!sH&9Q28Q29O1Q!|c'!sG$FQ1GQ1H!u|%g00YTQ1!vu%Z!s%4!x-+2:O1S2;!s2%<O1!s$$2S2=Q22O3Q1VO2S2>!zu%f:O2S2?O2S2@Q!}k'!}f'f!tS%0f9!tt&AQ1E!ti$6!s+$7!t{6!t#+!|T$!sy4i222HkpB1122i231k!s?$3!#6=0!vi$S2B!s9$6!s4$!vy$Z1S2C!t?;!s[&D!tC4Q1vQ2=!t&$>O1S2EO2S2F!xE$0!sa$_g00ZKS2Gg00[nS2Hp,2jnO1!tB$]WO2S2IO2!v%%p,1NQ2IO3S2JeS2KQ2J!sp'`!sJ-XQ1`O3S2LeS2MQ2L!sJ&!t%$sc!xq$!sQ&3szc!s>-3S2NeS2OQ2N!sZ%g00_8Q!{7,1gO2O1S2P!si,!#4m&Q2PO3S2QeS2RQ2Qp,2SC!vw'y!t/%2S2Sg00`aS2T!s8$Q13Q2<O1S2UO2S2!y1$WQ11Q2SQ2V!t0%Q1sQ2DO3S2Xf0!s?%p,1J!t%/jnO2S2YQ!s|$jnQ!st%ZO2S2[!st$YQ2ZQ!sf%!s1$!x3&0g00a=S2\g00a]S2]!|`$bIS2^Q!s3'iS2_!sP%cGS2`Q10f2O2f1Q!s2%3O2S2aO4S2bg00ceS2cQ10!sa$dCS2dg00dgS2e!s;'eRS2fg00f1S2gQ2gg00fQS2hg00g1S2i!t9%g\S2j!wy$j!s7%h?S2k!u&$4O2S2l!s?,bS2m!s?$^O2S2ng00iES2o!sc$!sX%!#59%2S2p!s9'5!s9+qO3O3O3S2rQ!sn&rO2O3S2sg00ihS2tg00jOS2u!sx$!sL+!{T$vO!#9N$k2S2wO7g00kRQ!ub&Q2hO2S2xg00l4f0f2Q23g00lfS2yg00mFS2z!y[%!s6%ff!vw$Q2zO3dg00nR!t6$yf1O3O4S2{i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!}<$7i284__x2!s4$8i294__x!}X%9!x|+!z-'WQ1Wf!s-%^Q1_f1!#3T$O2S2|!v>$Q1NQ2|!~x%3pB1127!s+$8!s+$9f0!#9w$!|&-1YO3S2}i2:7__arith!tt$:i2;2H!td%;i2<2H!t~%<f1f0O2n200100001012!s/$00i2=1a!sc$=i2>2H0!sW$>i2?1H!s1$?!sb=!s]'@;heq_!#?]&B212@i2A7!s;$zc!s7$Ai2B5heq_X!s5$Bi2C!s5$N!s5$CQ2Xg00o1S2~!vQ$s!v]'!#5k%!#F9$RQ2F!#Be$D1z!tk$Dg00oMS30Q22Q1V!~:$=f5O5Q2Df0O6!t+$?O4!sS$2f:f0f9O7i2E1e!s9$Ef!yq$8Q2AO1Q1E!#:B+!sv$O2S31Q2?O2Q1SQ1EQ24Q1HQ1}!sB&2!s7$!#9+2f1!#9'%<!#9'9F1s!s3$F!t@01u!s|$!t=$S33!t@&!sE,q!tC&4!t_+25f:!#B&+!#<u+!s;,3S35Q28Q35!sH1;!sH/6!sH$6!#=D734!uB&=!uB8!#<B'<!sw/7!#<G&!#;G&0Q17Q28!sR&1!#<n$38O1S39!tC?3O2S3:!vb8G2N!|9%G!#<m$!#<h8!v:,BO2!tP+!#=0-3O1Q!#<u4!tP'!#F$,3;!#<z71pQ2EO2S3<Q!#<-%!#;h$!#;:$!#:X+!#9~5lQ3;O3S3=!#9~/!#9Y-!sA%!#9Y/Q2\Q2]O1Q!#9J%Q2bQ!#8r%Q2d!#6++fQ2g!s%$hQ2iQ!#8I&!s+'!#6v'bO2O3S3>!s6'!ue,?O3S3@Q2tQ!#7R'3?O3O4Q2wO7Q2xQ2{!#6:$!#6-$!#5}$!#5u$!#5m$!#5e=Q2|!tJ$S3A!tB/B!#5`&!s9'!#5e6Q2}!#5C$!#5=$!#57B!#4S$!#5+$!#5#H!#4p$!#4e$!#4\$!#4S%3=Q!#4N%l!yD2!#4N&3<!y4+DQ30Q1kQ1V!sU$pf=O5Q3;!#4D3G!s+$2f=f0f<f3O!vU%!#4G'37O1!yp;g011ZQ!#NY&3C!#@O$Q1gO2!s1'^!s1,hO2pB1!u\$1000S3Dg012K!sf,E!|/-^Q1yO3S3FO1!s9'g!x%$_!sB$hO2g012l!sc,G!ws&!t$$Hg013L!sC,IQ2T!t]'S3!#BJ+Q3GO2Q2TQ3G!sB$O2S3K!sk'Lg0143!sk,M!sk$!tg$2!|1$!s4$!sh$12!sh$yO2!uZ'S3Ng014!v<-OQ3F!uA'h!uT$!sP'Pg015@!sP,Q!sP,3GQ1g!sP,Rg015fg016B!sU,SeS3TQ3S!~F:fJ!#LP&!#L>$3UO3!~O<!sX%OQ!sK'YQ2Zf>Q23g017lg018R!vf'O2Q3JeO1S3VQ3KQ!~x7`Q10f1O2!#3#&g0193S3W!#3+6g019WS3X!#3H8!#3_?lQ2tQ3?!~x&O6g01:;S3YQ2gO1Q!t=9Q!t8]2v!t8+Q!t3Ag01:]S3Z!t8U3?g01;AS3[Q2l!#5I'!tjB3[!tj-7!tj+!uIGm!tC$UO2S3\!sh'8O8O8!#6f@!#6T'f!#7a+3g01;hS3]!zs%Q38Q!s2+!#;d/f2!|H$f2!#QI%S3^!ss&3!z>$!#33-!s++127f0fTfGfJfSO4!#7/&212>i2H2H!#4l$Hi2I2H!#8U$I!#6m10!#Dn4J2H!uG%Ji2K2H5!s2$K!s^C!t{&H!t{$ei2L2H!t^%Li2M2H3!s2$M!s+$;!s+$<!tv%!#6|$i2N6__sat!#74$!#E^$!#8C6!t4%=!t4$!#@f%3U!w?$7Q39!#@d+!vv+O3!#B$@4!#DD9O2N1!w$$O!#@fC3U!#5K%U!x&&!#7`+!s9%3!#93$!s9,!ti/!#E'-k!#E'%_!#@~%!zB%`O2S3aQ1S!#AQ23a!#A96h!#A9%b!#A9ScQ3`O3S3c!#A9<c!#A9l3>!#@]0\O3S3d!#@`c3A!#@E%!v[%e!#@C~!#@CUc!#@C&c!zN1_!#@C'b!#@C/!#Z:$Q1V!sX$!#fn&5Q3`!#@J-!{9&3`O2g01<ES3f!#@|-Q3`!x{M!zh,`Q1lO3O1S3g!y$=g!y$P!#9_V3dQ2tQ3@!#9_+!y3]eQ3BO3!#7&'!y1~!y1SO6O!u7%O!s+$!#E_&>f0f=f4f1O9!x[%!sJ%f0O1i2P1n!t7$12F01021112E1112P!sQ$FQ33Q3f!#Qb$Q1s!#jW%2?!xz;Q3CQ3DQ3EQ3HQ3IQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ!#B<9!#F'+NQ1`fGO2Q1sO3O1!yP<!sX2L!sX0!yr%VQ3Kp-0!x4-!ys6_!s<$!s+%`Q10f4O2f2g01>OS3h!yk$O4S3if1Q2aO4!zI,!#AAm!#__$[O2S3j!#ALPQ!#AG8g01>mS3k!sB7f6O6!|@Bj!#A5:!uTX!#7I'jO3!uT$s!uT+!#ALD!}E/i2Q4__x!#N%$Qi2R4__p!#^S$R!xV3!#A3&16!}f-Q11f5Q12f4!#<Y&!yY,Wf2!#`d+3!#=o$O2S3lf5O!s@$3l!#d-%!~]/!#B,1!~i/!s+$Q!s+$Rf0!#C2-QO2fQ!#a=5fGfPO7!#3F&2!~r'!#`I$!#BYC!sL$J!s+$!#BMD!|L2E!|L+e!sG$L!s+$!#BN;!s+$!#BD;S3mO6O6Q1GQ3!#^@$Q3f!#^P$Q1sQ1|Q2?Q!sJ&31g01?QQ1}p,2mmQ21Q1VO4O6Q2@Q3f!#a@-!s\,!#58$f0O1!#4m>i2S2T!yb%Si2T2T!yt%Ti2U2T!#E#$Ui2V2T2!s2$Vi2W2T1!s2$W!#uA=Q2=Q!#x$%!t|$j!#zR3!#|\$!ya&Q2P!#}R/3n!y\%4S3oQ1|Q1jQ3o!#z2&!sr73n!#YS%p!#Y@,4Q1nQ!#}v$3nQ1fO2!#Qv%qQ1oO2S3r!ss33pO4S3sQ3q!#}l'3t!#lN$O3!#vy%Q!#`,7e!v'P!uLB!$%r%Q3sO3!uW$X!s70!uW-3rQ!tobI!#G5%u!s]M3uQ!$,$%3O2S3v!t<Q!uS'!w>-p,1XO4S3wO3O2Q!swMM!sR<GQ1Hg01AVp,1p!#Za$!$1J'3xQ1yg01C>S3yQ1Wp,3cnt!#_{-zO1S3{Q1IO5Q1LO2Q1OO2g01C^!su$3xQ1OQ3{Q1y!uH$!#Pt'yf0O2Q2T!#oa%yg01EfS3|Q3{O1S3}O2S3~!#L'$!#]u;FF!st,5O2S40Q2Tf5Q3~O2S41O2Q11Q!s;'!t4'FmS4!#\L$zO2S43!|U&44g01GJQ40Q4!s[2Q10f0i2X1x!vT$XQ10Q4!u9'!s9%S45Q!v%$46O1S47O2S48!u~$H3!sy$0Q23p-0Q40O2Q1Q!s1%Q40O3eO3g01HY!wx&2T!t=$!t8&!s4$Q10g01I>Q2T!#7,$O1i2Y1y!sJ$Y!sP%f5f5!#|3$f5O2Q3~Q48g01I\!xw'!s%/W!t1/!s1:W!t^'!#}/$1JB!tX+JeQ1W!tX&4O2i2Z1m!s]$Z!s+$P!vQ$y!#~i&yO2Q3}Q47g01KIS49g01KnS4:!t_,3|Q3|!tW:4:!so&3|!zx$!w7&Q3{Q46Q49Q10Q!sr+3y!sa/3|Q45g01LMQ3zQ3z!so'zO2O<O<OBO<O6f4O4Q!xk$M:!y+'g01M\!#a{&!s9%!#:{%43Q3z!}0$!z7%3z!#bO%!sD'1yO!yh$!s2$0!#Em?!~t$=O2!#>k$!|k$1X!#6t$4;Q1_f:!#d~%!uU%3!$$e%!#nv'!s>%f0Q3U!s1+16!s1,3Q1[O1S4<!s9,{!sD/2:!sj-13Q19!s6/o!sA05!sr&=!sY2ZQ1!{\$>!s>12;!sN2!t93ZQ4=O1S4?!s>5>O1!s;25!sv$S4@!s>/w!s^3?O1S4A!tn55!sy&S4B!t;5@!t;4<!sK5A!sK4ZQ4B!s;615!sx&S4C!sC2=!sS8!t$$S4D!sC8!t0$S4E!tJ5CO1S4F!s>-2E!sI3DO1S4G!sa5E!v|64FO1S4H!s>2!wa6GO1S4I!t{8!s~$S4J!s[5HO1S4K!s>2@!tS5I!w+7J!t}7K!s;4!xe6!te%G!$7x$S4L!u+8!t,$S4M!se;H!se'N!sH2!ya6L!u67M!s;7N!s;1D!s1,yQ1yn0112P0002!#T[$Z!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7KS4OO2S4P!#<u$<O2!#[<Jp,1XfB!#=#'!#<s$?Q!sp6YQ2Zp-0!#Uy3!#AW%N6Q2]g01NVS4Qg01OBS4R!sA%OkS4S!s1%PTS4TQ!s%$g01Q3S4U!#3u&VO2S4Wg01Q!s]&R;S4X!t-$a!#HH%Q!sm$Q4UO2S4YO3O3Q4QQ!t5$Q4W!sD'TQ!s{$2S4ZO3g01R\Q!tX'SHS4[!s1%T1!s-&!#db$\g01U;!sf$!tB%!$/N'14!s9'yO2O4O3O2S4\Q4ZO3!tI'[!s+$\Q4Y!s:1g01U\!st'ZQ1C!ub$2S4]!sZ'!u$+!s%%VO!$H[&4^!t0$!t23!s_+^Q!uw'!s6+^!#ON+g01VE!#I[$!#`:&O3!#`<1!#_s$!#`G36O2f5Q!#`B'f3!s2,!#`FE!#yO8!#_%98!#_%B!#`a$4=O2Q3[!$0^&DO2!#_95!t^P!#{/A!t;$p!#{&Hp!#`s;!t`t!#cf$z!uu+!vu;9O6!#bKhlQ2p!#bK%!s7%!$5F-lQ2nO3Q!$FF%q!s/'nQ3j!#Vj%!wv%!#3I%!#c2-!#c4N!s+$Qi2[4__x!#{M$[i2\4__x!sT%\!s+$Ri2]4__p!#M@$]!#4V:Q11f6Q12f5!y^%2Q3^!#~A16O2f9!#LL'1N!#cL$!#Kv'f3!$2`%_f5!#Kq$f6!|w&!u`%!#c^:!#cdB[!s+$\!#cp$!s+$]f0!$aS$!#V|&ZQ1]!~}%Q18!#WU$!sD&4OfCfFp,1XfDfEp,3CNTO!#bQ$!#pR{i2^2z!x+%^!s+$Li2_3Hj!sE%_!s+$!#v|6!#9s24O2S4_!w#+!#]c,wO!w3,1Q3xO2S4`!#:4,e!sr,!sg7!$c0$Q2GO2Q!s^1i2`2Hj!u]$`i2a1!s1%aO7O6!#]-7g01W1!#^z%!#\?7i2b3SZR!uX$b!s<$!$$4%o").
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma slot_geom :
  m_mem (get_meta_rec st3 g) = Some b /\ (s_regions st3) !! (fst b) = Some r /\ r_kind r = RKGroup
  /\ 0 <= snd b /\ snd b mod 16 = 0 /\ 0 <= idx /\ 16 <= strideg /\ strideg mod 16 = 0
  /\ X + strideg <= round_up_pg (r_len r) /\ 0 <= strideg * idx
  /\ (forall b' gh, (s_groups st3) !! b' = Some gh -> fst b' = fst b -> snd b' + 9 <= X - 4 \/ X + strideg - 4 <= snd b').
Proof.
  destruct SO as [Smem Sreg Skind Sb0 Sb16 Sidx Sli Sspan Ss16 Ssmod _ _ _ Snogrp _ _ _ _ _ _ _ _ _].
  fold strideg in Sspan, Ss16, Ssmod, Snogrp.
  assert (SK : 0 <= strideg * idx) by (apply Z.mul_nonneg_nonneg; lia).
  assert (SPAN1 : snd b + 16 + strideg * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact Sspan]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN1.
  repeat (split; [first [assumption | unfold X; lia] |]).
  intros b' gh Hb' Hf. unfold X. destruct (Snogrp b' gh Hb' Hf); lia.
Qed.

Lemma X_mod16 : X mod 16 = 0.
Proof.
  destruct slot_geom as (_ & _ & _ & B0 & B16 & IDX & S16 & SMOD & _).
  unfold X. rewrite Z.add_assoc, <- Z.add_mod_idemp_l, <- (Z.add_mod_idemp_l (snd b)), B16 by lia. cbn [Z.add].
  rewrite <- Z.mul_mod_idemp_l, SMOD by lia. reflexivity.
Qed.

Lemma nt_tail_hyps :
  meta_slot nt_stT mm
  /\ get_meta_rec nt_stT mm = mkMeta None None None 0 0 0 0 0 0
  /\ (s_regions nt_stT) !! (fst p) = Some r
  /\ 0 <= snd p /\ snd p mod 16 = 0 /\ snd p + 16 <= round_up_pg (r_len r)
  /\ (s_groups nt_stT) !! p = None
  /\ (forall b' gh, (s_groups nt_stT) !! b' = Some gh -> fst b' = fst p -> snd b' + 9 <= snd p \/ snd p + 9 <= snd b')
  /\ (forall o v t, snd p <= o < snd p + 12 -> (r_cells (get_shadow nt_stT (fst p))) !! o = Some (v, t) -> (t < s_tick nt_stT)%N)
  /\ s_tick nt_stT = s_tick st3.
Proof.
  ltac2:(KReplay.run1z (kr_t_MM02 ()) [] "#%\<p%1p%2p%3p%4p%5p%6p'2g01Y2g000NS10g00>;S11g01[6g01\Yg00P8S12p,3st3p,1gO2S13O1g01^=S14g01^_S15p,1bO2O3S16Q10Q!sj$`BS17g01`dS18!sY$bKS19g00<fS1:Q18g00R=S1;Q1:g00RQS1<g00RjS1=Q18O4S1>g01b_S1?Q1:Q1<Q!s?+@g00<IS1A!sb%00S1B!tS$3S1Cg01c8S1D!u,%O1O6Q14Q18p,1rO2S1EO3S1F!tw+d`g01fF!sD$1g01gkO3S1GQ!v0$0iS1Hg00JDS1Ig00C4S1J!t\$!t>+KO2S1L!su%Q1Bg012lS1MQ1Kg001ES1Ng00CQS1OQ!s%'g001cS1PO1O1S1QO1S1R!s2%SO2S1TQ1IO3S1U!s{$HQ1Ip,3idxO2S1V!s:'Sp,7stride!w\$W!tO+Q1M!sA,Q!sx%X!sx&Y!sd%g00BWS1Zp,1X!sm1[g01iQg01k;!v/%O1S1\O2S1]!t[+g00D6S1^!s`,!tm,_O2S1`g01l_S1a!vG%O2S1bg01m?S1c!tr$7Q1cO1Q19Q1bQ1cQ1;Q15g01nd!xW'Bg01oBS1dO4S1eg01o[!xr-BQ1dg020<S1fO6S1gQ1cO4S1hQ1?Q15Q1eQ!s:+if1g020ZS1j!y#2cf0O2S1kO3!tc$:Q!ye$Q1Bf!{1$lQ1CO3g01M\S1m!uq$ZQ!xk'f3O3S1nQ!xK$2HS1oQ!x6%pO1S1qO2S1rg00=DS1sp,1XQ1N!sG&tO2S1uO2!sw$sQ1[Q!s9%vQ1nO2O2pB1000!s+%i202ghpB1120i212b'!s2$1S1wO2S1!w8$yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2!x'$6Q21!{=$22Ag01W1S22p,2mmO2S23!{w'248S24Q12Q!sD-5g025]g01:;S26Q15O1Q!s-31I!s%2O9S27O3S28!z['7Q18!xg&:Q18Q1>Q1@!w>+p,1pO3S29Q1DQ22!wo%EO3S2:!z;+Q!}5-!sS$;O2S2<!{d/Q2;!{]$!{Z%2=!sb'Z!s?,\O2S2>!td-!zM'5!zM$hQ1ip,1pQ1j!tV'26!sK$O3S2?!s^$!zw%!{37hQ1if1!sb-1kO3S2@!y|'lQ29O3S2AQ!ym&rQ2;!y#&!tr%qO2S2B!y#6!xy%!xs&2C!tW$B!s%$!v@'2;f2O2g00`aS2Df2!sy'N!#4'&oQ!#3~%2EO1S2FO1S2GO2O2O2S2H!uH'a!s{%O2S2IO1S2J!uV$BQ2I!}c$BQ1dQ1fQ2IO4S2K!},$!s:1Lf3g027BS2Mg008_S2NQ22Q29O!v2&4Q2Ig00B7S2O!t;%f2f1O4O2O3S2Pg028hS2Qf2g00VVS2R!vl%!|-221t!v+$2i231v!s1$3i241o!s1$4S2S!w<&!sf&Q2R!~d+3S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2!yF$]f!|R,Q1FQ20Q!s:%!s1$10Q1GQ1~!s:&!s1$10Q1LQ1}!s:&!s1$10Q1UQ1|!s:&!s1$10Q1VQ1{!s:&!s1$10Q1WQ1z!s:&!s1$10Q1YQ1y!s:&!s1$10Q1]Q1x!s:&!s1$10Q1`Q1w!s:&`Q1wg029D!{W'>!|o'Q!#;l,3S2^!sG'h!z|'Q!#64,3S2_!sG';!#6e'g02;GO4S2`g02<lS2a!w/&a!s_/bQ10Q2T!se':g02>RS2c!sR&c!sR,!sI%g00bIS2d!zH'BO2O1g02@;S2e!s[&e!s[52Adg02CIS2f!sK&f!sK/!u/0!t%$5!t%%4g02DmS2g!s\&g!s\,!|%'hO2S2iO2S2jO2S2k!#6R$2^Q2k!w,%!s1%10Q2_Q2j!s:&!s1$10Q2bQ2i!s:&!s1$!v,%2h!s:&TQ2hg02FSS2lQ23Q2\g02Fn!tU%!#7/&g0051S2mQ2`!v}-Q2`Q11Q2`f0!w;0i251gpB0125g00QcS2n!s_1O2Q!ws&f5O6p,4MSmmO5Q2lQ28Q2[Q2mQ24g00X[S2o!v\$5!tV$!#8d$3S2pg00Y;S2qQ2pO1S2r!sV$2I3Q2pg02IG!w#$5!sa%O1Q1e!sf-6O2S2sQ27Q!#E8+!#9d%tn20010!s#$2!s-$!s'$Q24!u`$4f0Q27O3i261m!uX$6Q2sQ2oQ2pQ2rO2!s1+!sU%!s5,!sa&Q!t0=7O3f0!sT$n!s`$7O2i271e!t5$7f0O1!sn$n!v&'O2!ub&_S2u!t='t!sn%1f0O1O2i283HeqpB2128i291n!ss$9f0O1i2:1s!tZ$12:!tZ%12710129!sV$:Q25g02J>!t;%1O6!we$:Q2ZQ2m!~$%!xw+1>Q!#<S<!t>$!#<>$!y'%fb!~d'f=!s}&<Q2Y!uR$BQ1sQ1^g00ZKS2vg00[nS2wp,2jnO1O2g00]WS2xO2S2yO2!tE$Bp,1NQ2yO3S2zeS2{Q2z!ss'ZQ1K!s+$SQ1_!|^%|!s]-XQ2|O3S2}eS2~Q2}!s]&!t?$sc!zh$!sQ&3szc!s>-3S30eS31Q30!sZ%g00_8Q13O1S32!s],!#G5'32O3S33eS34Q33g01FFS35Q2T!sP%g02L@S36!#8}&O1S37Q!s6$!|D+1S38O3S39g01HYS3:!#?v$!#5-$O1Q36!sr%O!#>+$:g02L^!s9%Q36f1!sI$!y0$!#EN%!y>$3g02M;!s1$2O3i2;1y!wm$;i2<1x!s1$<S3;!#:f'37!vC&37O2!tm-Q38!s?'8O2O<S3<f5O4S3=Q39g02M\S3>!uE2?!#B9%38O2S3@Q!sG$!uv+A!sD'7O2S3Bg02N?S3C!x@$SfaO3S3D!#Bz&SO2S3E!s4'TO2S3F!#=A$S3GQ3C!#K_23H!#LN&!#KK+Q!sg,XO2S3I!#>0-S3Jp,2S!#A0$!s`%2scO2S3KQ2D!s3$!#@z+2FO1!u:%LO2S3MO2S3NQ10Q3KQ3M!t3&2|O2S3Of!s<&p,1J!t'/jnO2S3P!t'%jnQ!sq%QO2S3R!sq$PQ3QQ!sf%!s1$!#Bn%Bg01N6S3Sg00a]S3Tg01R\S3Ug01OBS3V!sI%OkS3W!s1%PTS3XQ!s%$g01Q3S3Y!u3%ZO1S3[O2S3\Q!s^$Q!sY$!sQ$YO1O2S3]!s9'YO2S3^O3S3_O3g01VES3`!}f$a=S3aQ3T!z6$2d!s0$g00biS3b!|G%cGS3c!#Lm$2S3df1Q!s5%3O2S3eO4S3fg00ceS3g!{E$g0193S3hg00dgS3i!s;&0eRS3jg00f1S3kQ3kg00fQS3lg00dCS3mQ!sQ&Q3jQ!sG$Q!sB$g1S3!}y&hbS3o!ve$IO2S3pg01;AS3qg00iES3r!sL&?S3s!sL$O!#FR$2S3tQ!s9&o!s9+uO3S3vO4g00k2S3wO7Q26Q3kO1Q3h!tZ7Q!tq9Q!tl$Q!tg&!z|$xQ3qQ3tO4Q3wO7S3y!t$ap!su$!u6%PO2S3z!t$&!s},!sfDg00g\S3{!s7$zQ!s/&xQ3vO3O3!sv&O8O8O8g00kR!sv,lO2S3|g00l4f0f2Q2ng00lfS3}g00mFS3~!#6N$!s6%ff0f2O2Q3~O3dg00nR!wv%f1O3O4S40i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1pB012@i2A4__x2!s4$Ai2B4__x!#:V$B!|p+!#3+&^f1f2O2!#MX%Sf!s0'I!s0,Q1Zf3!#9w&^f4f5!#C]$!#Mt3!#Mz&@!s+$A!s+$Bf0!#X/$!#4l-KfVfbfnO6i2C7__arith!u@$Ci2D2H!u0%Di2E2H!uJ%E!#8&$!#?^,1!#?_$00i2F1a!sc$Fi2G2H0!sW$Gi2H1H!s1$H!sb=!s]'I7__sat17!s7$Ii2J!s7&8!s7$Ji2K5cstr!sW%Ki2L4cstr!s4$Li2M3PT!sA%Mi2N;heq_!#Zz&B212Ni2O7!s;$zc!s7$Oi2P5heq_X!s5$Pi2Q!s5$N!s5$Q!w<'!#TZ%Q2O!#;k&CQ2|O4O3O2eQ2<eQ2lQ2=Q2Xg02O0!s4$>Q2WQ!#>|%~Q2}Q!#=u$34Q33Q3=Q39Q3?Q3@Q3AQ3BQ3DQ3GQ3HQ!#8h&!#812Z!#Yv$!#UN'41!#8:/!#7m-!sA%!#7m/Q3SQ3TQ3U!#6y0ZO2Q3_O3Q3`O2Q!#6W'S42!#6Z&Q3b!sP$!s+%ef2g01>OS43!|}$O4f1Q!s2+S44Q!#6S%!#3@X!~M+!#3C$QO2S45O3!#4M/!#4J`xQ3qQ45!#5A&46!#4BI!th+x!t]2O8O8Q3|Q4!z5%=!~t%!~k%!~c%!~[%!~S7Z!#4'$f1!~R+3O2S47!sC&2!x\$f3!#Y25!~64!~0,\p,1XfZfbO5!~#%!}y%!}sC!}7%!}h%!}cI!}X%!}M%!}D%!}<%!}5%!|~%!|s%!|j%!|a-Z!|a8p,1XO4O3S48!{N,eQ2>!|m%?Q2VQ2m!#U+$!#JK+h!#JK&!#^:8f0!#^4-!uP$5!#^a8!#Dy'6S49!sx+2n!s1'f0!#HW%!s@&49f0O3S4:!s8%Q4:!sD-f1!tC,i2R1E!wq$Rf1!#_U149Q1kO3Q!#N3$!u=+4Q1c!y,$!sk+fF!uD$1f!#J@$:!#\q$4!#_b%2BQ1uO2S4;!v~$vQ2;O2S4<O2Q1mQ4;Q4<g01;hS4=f0Q4;!#M4-Q2vg01KnS4>!#CH$C>S4?!#M:%Q1NQ1PO1Q!sC$f0!#El&!#_b$4@!s>0!#_z'4A!s>,t!sI3!sd,B!s~12E!t62o!sy/C!sC2R!s6/q!tn24BO1S4D!sI-2G!t%24CO1S4E!uQ5pO1S4F!s>44DO1!tn42FO1S4G!s>44EO1S4H!sk5!sV$I!tC5o!t-&S4J!s[5G!tH64HO1S4K!sS5I!sS4OQ4J!s;61o!t$&S4L!t,5KO1S4M!s[8!t0$S4N!sC8!t8$S4O!tR5LO1S4P!t85MO1S4Q!sV5NO1S4R!s>5O!v+7PO1S4S!s>5QO1S4T!sk5RO1S4U!u88!t-$S4V!s[5SO1S4W!t35TO1S4X!s>5U!wQ7V!u57W!s;7XO1S4Y!tr5!tu%RO!#O{$4Z!u<8!t5$S4[!se;S!se'\!tG5YO1S4]!u15Z!uF7[!s;7\!uF7]!t?%^!s>,IQ1In0112900020010126!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7:S4_!s:4O2Q2xO2S4`!#cK/4`O3S4aeS4bQ4aQ!#br-!}9$Q4?!#b`%!}Y$PO1Q!t'6S4c!#c?14cO3S4deS4eQ4d!#LA&5Q2TQ39Q3<f=O4S4f!#LQ3!#_S&iO3S4g!#L^=4=!#LJ<=!#LJ&p-0Q1B!#K{&!#Kv7!#K`%f!s<+cQ1Bf1O2S4h!#L#-!#L50!#L2fs!tM$DO2S4i!#Yb&qO2S4jO3!#X,$jOS4k!sL$!sG+tO2S4l!#X,'!#Ka&g01>mS4!tD8f3O6!#KGBi2S4__p!#Tn$S!vU&!#KF%!td&nQ1sf0!tP$O2f2!#K03Sf0Q4=p,1XfDO3!#Jv$i2T2H!#Gx$T!#K&$!#J|GE!#K&$!#J|y4=eQ4=!#oM$Hf0O1Q4<Q!{e/!zq/!za5!zTl!zWSdf2!zM02!zMj!yy%!zS%4iQ3tO3Q4l!#Qz$4i!#SYJ!#aG+!zD:4O6S4o!#RjO!zG+!zJ%sQ1Z!y&%!zD$!#Rr,1O2f4!#R`?!z\,!#Rg+fDfj!#R`/!zb~!zbc!#wk/1000!s'$!sT$4O!#_i$R!s+$0!{8$!#PM0!#P0'!#Qa,!s;+!sc&n101124!t-%1250!so$!t/$R!t5%!$%_&f9!#vB%CQ2U!$2$%2@Q2Ag00o1S4p!$&3/!#T&3!$2X,4!#wN$4Q1cf3O2!#wU'!$&j-f=O6!si>3Q!$:K52O2O3fFf4f3f0f1!#Ra'!$:4-4O3S4q!#52%rQ!$9^'vQ4q!#e8$!sY45O3S4s!sY$!sV0s!sT86O3S4t!t/&up,1X!sX&!#`4%!s>$vQ4!#6N$0Q1HQ4u!s~%!#aI;!$#F$!$<m,;O3S4wQ1C!#v`%BQ36Q4wO1S4xQ36Q1CO1S4yO3S4zQ!#wf>3;Q4wQ4x!#>:&xO2Q1CQ4y!s7'yO2O<f8O4S4{Q4z!#=b/>O4S4|!#6#,>!tp,>O3S4}O1S4~!ut$I!tp$}O1O2S50!#>5&>!tx%51!sJ&4yO2S52!#>N+lO3S53!#d->!wG4EO3S54!w/$!wD,4vQ54O2O2S55!#7Q;!sr5JO3S56!sr66!sr%7!#8&Kd!#?,rzQ4jO3S58Q3q!#7r&tQ!#>b72Q2S59!t8U!t&%!#e5+4oO7!#7m[!#?/$1!#?/%!w2+f1!v|$f2!#cU1!#7m4!w@%!wa+NO3S5:!w^%Q5:fGO4!tV$!#7y~!#7y'i2U5cstr2!s5$Ui2V!s5$!#66$V!s+$!#8?/i2W3Hf!so%W!s+$!#8L5!#8D+!#3h&t!~s>!}E%!}5/4~Q!|h+51Q52Q!|H@!{o>!{>71BQ!#li,4!#?bl3tQ45!#?b,!#xb5!t09!#kh,!{D:!#?y95O6S5;!|tHtQ!#He%!te,!#lGR!{r4!#@d/2!#@d&0O2Q47Q1mf5!|$&3!|$+!#lUB!|2/1ZQ5:!#4`,!$Q:-!|8&fmO6!t|$!#A5~!#A50U!s+$!|$6!s+$!{yF!#A?>!#3S%4rQ48!#<[&Q48!#=H$!#=m$e!sJ,!$Jh&2B!sB'i2X3Hb'!ss$Xi2Y2Hf!tG$Y!s+$X!s+$!#zP$1Q2lQ2SQ2T!x8':Q2HQ2PQ2m!s2$!$3l+1:Q2Qf3f0!#BH%9Q4pQ!$JD-2KQ2Lf4Q2MQ!$Ip$1C!$Ip%2JQ11Q2Jf0!$I{$Q!$Iv'4f3!$Iv$!sy$4f0!su:!$AL%!sx'S5<g02QVf4g002m!$1t&!#U/$!#Th$!v2$!#Ts&^O2O2g02S`S5=f5O1!v\$1Q1Bf6Q!$T]%4AO2S5>O3!sB7@O2S5?!sB8!tD&O2S5@O3g00=aS5A!vm'0!$3`'!#If$Hf0p,3cnt!#<^$!#@R$Bf7Q1Z!#B0&2GO2S5CQ1^f0Q1^Q1S!uH'S5D!s]%EO3O2i2Z1j!vV$Z!$%O$!#NY$!sw'!uA$!#6k;|!#WX;!~}$!#6c%g012KS5F!$7k25GQ2q!#C/%1S!$S|$5HO1S5I!#Y4&!sW,Z!u;%g00E1S5J!sr4KO2Q1X!xs%1000S5Lg013LS5!$]l35NQ2D!$9m'5OQ10Q3I!s:$!#~n$O2S5P!sm'Qg0143S5R!sm4S!sY$!u/$2S5TQ10!s7'!#F[&X!sB$!#4V&S5Ug014ZS5V!sr4WQ5!$SJ$BQ5K!v%$!sZ'Xg015@S5Y!sZ4Z!sZ,!$_u/!sa+[g015fS5\g016BS5]!si4^eS5_Q5^Q5F!x#%O2S5`Q!wG'!$B\&^Q1SQ5J!sI,aO2Q1T!w4/bQ5M!sF,cQ!vu&F!v1$T!vu+d!sV'eQ5R!sV,fQ!v^0T!v^&T!v^2gQ5V!s[,h!vR-a!vR0iQ5Y!sN,j!vF-TQ1K!sN,kQ5\Q5]!sQ,leS5mQ5l!#WrYf>Q2ng017lg018R!yz'O2Q5OeS5nO1S5oQ5dfEQ!s3%pQ5Pp-0!#XRH!#XX02Q3dO4f2!s='h!#X_<S5q!#H&`sQ1BQ2FO2S5rg00ihS5sQ!#_s14AO2!#H43!t=:g01:]S5t!#AYUiQ3qQ5r!$,f&5uQ4o!t>-5;O8S5v!#H^Ni2[4__p!#:-$[!wT0!#5\$1!#`z$!uW%!#70$!#@1$f3O2f5!yc'w!#Ht:!s+$[f0Q4=Q2DfZQ5CO2fZp,1XfRfW!#?\+212Ei2\2H!$73$\i2]3H15!tg$]i2^3H14!s3$^!$7~D_3H1!#;V$_i2`3H1!uV%`!s`CQ4=ei2a3H1!#I,$ai2b3H1!sD%bi2c2H!$Pp$ci2d2H!$8t$d!t~'e2H!uD%ei2f2H!#\=$fi2g2H!#KN$!$8e$T!s+$D!uh%!s+$G!s+$!#[aS!uJ$R!#J;$m!#:S+!#<R/7Q5@O3Q!#<<-!#;x'8Q!#;L$!#;G/!s`+8!sp28!sp>9!sp4!#<7-9!sp%!#Wq=!#V='@O4!#<D2!#Kw,Q5GQ5LQ5NQ5QQ5SQ5UQ5WQ5XQ5ZQ5[Q!#7s%`Q5bQ5cQ5eQ5fQ5gQ5hQ5iQ5jQ5kQ!#57^Q5oQ5dQ!#4fD!#3xa5rQ!#3h5@!#3h6!~KQ!~CD!t2$Q!~'L\!~'%!$8R$RfY!~'1!s+$\!}v%!}oI!}h%!}aM!s0$!$D2$b!s+$!$BE$!}G&!s+$!sJ%!$Gv$!}5~!}5'9!|3>:!|35!s^+:!s^>;!s^2!|i/;!s^%!|iGB!|i5!#F/'nO!|s~!|s~!|ss!#KO,x!|{~!|{$!t:+!}$O^!}$%^!}$&[!}$~!}$~!}$f!|88<!|83!sL8=!sL0!|\&!sI1?!sI&Q!#Q3-!#sj$f1!#Q3+!sT&@Q1ZQ!#P|$1Q!#Pn$O3!s~&!sc'!ss$Hf3!sc4C!sc,4!sc,!~/GJ!~/>v!~/~!~/a!wW'!s%'3SQ3Tg01NVS5yQ!$`p&QR!s-%R;S5z!$]O$DS!|>&!$`W,XQ3[O1O1S5{O2S5|O3Q3]O3Q!sp'!sQ,5{!~5%}Q3\O3!$QP'g01SHS5~!s1%T1!s-&Z!tk$Qg01U;Q1BQ!tR$!}h,Q1P!s9'IO2!$TG$S60!tJ%!tG%!sy$Q60Q3^!s:25}Q5}!s:1g01U\Q!#={%S61!sP'|!sx$O3!st'!s?/^O3!s$,Q3`!#CE%!$c43!#M[=5!$-`%4O2O4!$#C+ef5!#Mb/5!#N@:!sc$5!sc$!sX0!#7>e!#eA%!$#o'oQ1B!#Zt$62O3S63Q3rQ!#N['1oQ2E!y1%!s<%x!$/y&BO2S64!vE&!#giH!#NWV5xQ3qQ64!t1'!sS@64Q3q!#C\&^O2!#gj'!thZ5u!vpCg02UeS65Q63!t;L!$'LD7O6!$dA$!#ipNi2h4__x!#O0$hi2i4__x!#OK$i!#;~%!#3&4!#6$$!$bi$Zf2!xw$!#6/$1^!$'z%!#66%!#cL/!$cP%f2!#cD%!sD%!$cN$Q2Df5Q1Zf4Q!%1?&Q47f9!#js1!#k#B!%8u$i!#=B$f0Q4=fWff!$,2$3szc!$,8,Rfafcp+01FO:!v<$!#=K~!#=K~!#=KWi2j2H!#eA$j!u&?!$[W'Z!sL712<!sL+!#lp>!sF-1!sF[Q2qQ!#i`$O1!v=%HO2!$,W$2JQ5<!#kN23f2!#kN%,6FRESH3f5f4f!#=bH;!#=b=gO!$${?0Q1Hp,1Xf@!{<%@Q1vO!$+v$!$$a9!sX+E!sX%E!sX-P!$fE/!$eo-f!#7}B!#67V3z!$rk066!sVBtQ65!$$}+6!#Rq+!$f%g3u!#Ij3!uK9!tvI!#zq/zQ3u!#zq%O!#y+X!#5g,0Q1Hf0!$`B$Df1!$B;$!#4w,!sH&2f3!sH%3!#yS%2f4O!#yS$O2!$fgNfI!yG$Ffh!$ff~!$ff\f0O5i2k2H!#51$k!%&i&f6O6!tF$ki2l2Ho!s2$l!s+$!#Iv$!#v4&1O4!s$3i2m2_!$sQ$mi2n2P!#{[$n!u8+!#3A$1!#4m1Hi2o2P!wy%o!sREp2P!v8%p!sREq2P!$=0$q!sR?!#d1$r3NO!t#%ri2s2SK!s2$s!t3Et4SPAN!s4$t!sTEu4SMO!xu%u!sTEv3S1!wV%v!sSEw3ID!#|W$w!sSEx3B!t$&x!sSEy2B!s2%y!sREz5Skind!s5$z!sUE{4Sre!%>?${!sTE|4Sme!%<;$|!xACo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Let stF := st_model nt_stT sc cnt (cnt - 1) mm p.

Lemma ntF_rec_mt : get_meta_rec stF mm = sm_rec sc cnt (cnt - 1) 0 mm p.
Proof.
  apply smg_rec_mt; [exact SC| exact CNT| apply (proj1 (proj2 nt_tail_hyps))| apply (proj1 (proj2 (proj2 (proj2 nt_tail_hyps))))].
Qed.

Lemma ntF_stride : get_stride (get_meta_rec stF mm) = 16 * szc.
Proof. rewrite ntF_rec_mt, smg_stride by (exact SC || exact CNT). rewrite andb_false_r. reflexivity. Qed.

Lemma ntF_shadow_eq : s_shadow stF = s_shadow (hdr_havoc p nt_stT).
Proof. exact (proj1 (proj2 (smg_proj nt_stT sc cnt (cnt - 1) mm p))). Qed.

Lemma ntF_cell_read_other o : ~ (X <= o < X + 12) ->
  cell_read (get_shadow stF (fst b)) o = cell_read (get_shadow nt_stT (fst b)) o.
Proof.
  intros Ho. unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p). apply cell_read_hdr_havoc_other; [exact X_mod16| exact Ho].
Qed.

Lemma ntF_cells o : (r_cells (get_shadow stF (fst b))) !! o = (r_cells (get_shadow nt_stT (fst b))) !! o.
Proof.
  unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p). rewrite (proj1 (cells_hdr_havoc nt_stT p)). reflexivity.
Qed.

Lemma ntF_havp : r_havp (get_shadow stF (fst b)) = r_havp (get_shadow st3 (fst b)).
Proof.
  unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p) at 1. rewrite (proj2 (cells_hdr_havoc nt_stT p)). unfold p. cbn [fst]. apply (proj2 ntT_hav).
Qed.

Lemma ntF_hav u : u <> X / 16 -> (r_hav (get_shadow stF (fst b))) !! u = (r_hav (get_shadow st3 (fst b))) !! u.
Proof.
  intros NE. unfold get_shadow at 1. rewrite ntF_shadow_eq. fold (get_shadow (hdr_havoc p nt_stT) (fst b)).
  change (fst b) with (fst p) at 1. rewrite hav_hdr_havoc_other by exact NE. unfold p. cbn [fst]. rewrite (proj1 ntT_hav). reflexivity.
Qed.

(* [comment removed for export] *)
Lemma nt_slot_ok (req : Z) : 0 <= req -> req + 4 <= 16 * szc -> slot_ok stF mm p r 0 req.
Proof.
  ltac2:(KReplay.run1z (kr_t_MM02 ()) [] "#'{Gp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000iS11g00JDS12f0O2S13Q!s8$BWS14f1g001ES15g00CQS16Q16g001cS17O1O1S18O1S19O2g00D6S1:Q15Q!sM$Q!sA%;O1S1<O1S1=p,3szcO2S1>!sV$2mg000NS1?Q11!s^$7O1!sK,@Q1!s4&Q!tN$2HS1AQ!s%E!tg&BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO2S1NO2g01Y2Q1?g00>;S1Og01[6S1Pg01\YS1Qg00P8S1Rp,3st3p,1gO2S1SO1g01^=S1Tg01^_S1Up,1bO2O3S1VQ1?Q!sp$`BS1Wg01`dS1X!sY$bKS1Yg00<fS1ZQ1Xg00R=S1[Q1Zg00RQS1\g00RjS1]Q1XO4S1^g01b_S1_Q1ZQ1\Q!s?+`g00<IS1a!s?$0!tN$3S1bg01c8S1c!u$%O1O6Q1TQ1Xp,1rO2S1dO3S1e!tr+d`g01fF!sD$1g01gkO3S1fQ!wt&2g00C4S1g!t41hO2S1i!sk%Q10g012lS1jQ1hQ1=O2S1kQ1!v'$l!so+p,3idxO2S1m!s:'=p,7stride!vt$n!sv+Q1j!sA,!sx&o!sx&p!sd'4p,1X!sh1qg01iQg01k;!uG%O1S!ul%s!tV+Q1:!s[,!tc,tO2S1ug01l_S1v!ud%O2S1wg01m?S1x!th$WQ1xO1Q1YQ1wQ1xQ1[Q1Ug01nd!we'0g01oBS1yO4S1zg01o[!x$-0Q1yg020<S1{O6S1|Q1xO4S1}Q1_Q1UQ1zQ!s:+~f1g020ZS20!x:2x!}y$21O3!tc$ZQ!xs'f2O3S22Q1bO3g01M\S23!vJ%Q!x0'f3O3S24!}>$A!}s%25O1S26O2S27g00=DS28p,1XQ19O2S29O2Q11Q28Q1q!s9&:Q24O2O2pB1000!s+%i202ghpB1120i212b'!s2$1S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2!wq$VQ2Dg02VLS2E!uu$Fp,2mmp,1pp,1rQ12f5O6f0!sP%!sY$eQ2CQ!sT<9!sT%!sK$1?Q1fQ2B!sT==!sT%!sK$1?Q1iQ2A!sT=A!sT%!sK$1?Q1lQ2@!sT=E!sT%!sK$1?Q1mQ2?!sT=I!sT%!sK$1?Q1nQ2>!sT=M!sT%!sK$1?Q1pQ2=!sT=Q!sT%!sK$1?Q1sQ2<!sT=U!sT%!sK$1?Q1uQ2;!sT=Y!sT%uQ2;g02X>Q1?g022AS2Fg01W1S2G!sZ$O2S2H!~X%g0248S2IQ1RQ!sD+g025]g01:;S2JQ1UO1Q!s-312!s%2O9O3S2K!#3V&WQ1X!}l&ZQ1XQ1^Q1`Q!#68,pO3S2LQ1cQ2G!|t%dO3S2M!#3;,g!sS1NO2S2O!#4_-Q2N!#4X$2P!#4X$2Q!#4X'!sB,RQ1rO2S2S!tj-!#3X&UQ1xQ1}Q1~p,1pQ20!t\'2J!sK$O3S2T!s^$!#4&$!#4>6}Q1~f1!sb/!#3++22Q2LO3S2UQ!~u%27Q2N!~<%!tr%!~c%V!~<6!~6%!~0'W!tT$0!s%$Z!u\&2Nf2O2g00`aS2Xf2!um'!#>f'!#=J'2YO1S2ZO1S2[O2O2O2!uB'v!sx%O2S2\!uM&0Q2\Q1[!#69$Q1{Q2\O4Q1_!s71f3g027Bg008_S2]Q2GQ2LO2!#60&2\g00B7S2^!t/%f2f1O4O2O3g028hf2g00VVS2_!vT%!#5-121t!uo$2i231v!s1$3i241o!s1$4S2`!w#'!sf%Q2_!#7W'3S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2i!#5P$2HQ2i!|e=^!|e$!sK%1?Q2KQ2h!sT=b!sT%!sK$1?Q2MQ2g!sT=f!sT%!sK$1?Q2OQ2f!sT=j!sT%!sK$1?Q2QQ2e!sT=n!sT%!sK$1?Q2SQ2d!sT=r!sT%!sK$1?Q2TQ2c!sT=v!sT%!sK$1?Q2WQ2b!sT=z!sT%!sK$1?Q2`Q2a!sT=~!sT%`Q2ag02ZE!#A#&0_8S2jQ!#DH%F!#4y'kO1S2lQ1>!yr$\JQ28p,3cnt!#Fx&O2S2mg00QcS2n!{F$8Q1:g00ZKS2og00[nS2pp,2jnO1!|_$]WO2S2q!|5&0p,1NQ2qO3S2reS2sQ2rQ!sp%14Q1h!s+$=Q1tO2O2S2t!s]-XQ2tO3S2ueS2vQ2u!s]&!t<$scO1!sQ,3szc!s>-3S2weS2xQ2w!sZ'jQ1SO1S2y!s[,!#C7'2yO3S2zeS2{Q2zg01FFS2|Q2a!v['2L@S2}!|>'O1S2~Q!s6$!|F+1S30O3S31g01HYS32!#6}$!|w%O1Q2}!sr%O1!s?$Zg02L^!#72%2}f1!sI$f0O!#5T'f1f0!wY$M;!s1$2O3i251ypB0125i261x!s1$6S33!~#,~!ue'~O2!tm-Q30!s?&30O2O<S34f5O4S35Q31g02M\S36!uE27!#9@%30O2S38Q!sG$!uv'39!sD&2~O2S3:g02N?S3;!#Gw$fvO3!#9~&=O2S3<!s4'kO2S3=!#4W$S3>Q3;!#G^23!#HM'!#GO+Q!sg,oO2S3@!#5F-S3AQ3;!#:P$fOO3!sS,2PO2S3B!sM'Cp,2SC!#;i'!yB%2S3DQ2X!s3$!#8J+2ZO1!u^%EO2S3FO2S3GQ1?Q3DQ3F!si+Q2mO2S3HQ11Q2m!se$DO1S3I!{1$3Jf0!sW%p,1J!tF/jnO2S3K!tF%jnQ!t4%LO2S3M!t4$KQ3LQ!sf%!s1$!}w$a=S3Ng00a]S3OO1g00bIS3PQ!s3&cGS3QQ10f1O2S3Rg00ceS3S!z2$g0193S3Tg00dgS3U!s;&0eRS3Vg00f1S3WQ3Wg00fQS3Xg01:]S3YQ!sQ&Q3VQ!sG$Q3Xg00dCS3Z!sB:g1S3[!u#%hbS3\!{k$!#3P'3]g01;AS3^g00h?S3!#;^$7O2S3`O4g00k2S3aO7S3bQ!t29Q!t,$Q3`Q3^Q!t-,6Q1<O1S3cO1S3dO2S3eO4Q!sq%fO7Q2JQ3WO1Q!uK9!t:B!t4%!xC$gQ!u2$jOS3h!tV']O3S3i!t=+j!stBi!u0,!yA$!s^%O7O8g00kR!sa,XO2S3kg00l4f0f2Q2ng00lfS3lg00mFS3m!#4{$!s6%ff0f2O2Q3mO3dg00nR!u+%f1O3O4S3ni274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:!sr$!#X`-f!~v$oQ11f0Q!w8%p!#Lz%!|&%8f1!xh/qO2S3rQ11Q3q!un%!#@E+12:f0!#9m$p,3CNTO2i2;7__arith!t]$;i2<2H2!t[$<i2=2H!tg%=!#5t$n20010!s#$12!s/&i2>1a!sc$>i2?2H0!sW$?i2@1H!s1$@!sb=!s]'A7__sat17!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D5cstr!sh%Di2E4cstr!s4$Ei2F4TTK!sB%Fi2G;heq_!#U2&B212Gi2H7!s;$zc!s7$Hi2I5heq_X!s5$Ii2J!s5$N!s5$J!w8&!w_/g02^HQ2mO1S3sO2S3tQ2XQ3sg02`0S3u!|='!#F[$3v!x'&w!#4c$x!wh$uQ3v!#54%yQ!sl%z!t9%3xQ3z!#?e;p+01!#P=$!sN$g02`M!#M1$sc!#?=%2m!s[+O6Q!#Jt%^Q1cg02bC!sS?S3{O1!#Lc'3S3|!se'!#WY+g00SHO4g00ToS3}Q!sY$3}g02d9!#Kl$GO2!sd%~!sd'}Q20!sO$g02ea!#LF'g02f5!s40Q!#XA0O4p,1pg02g1Q1TQ1U!#Oh'0IFQ2m!{L&S40!#LN'7O3S41!u,-!sv&g02;GO4S42g02<lS43!u0%43!uc'44!s\'ZQ2_!sD%!#<~&3!sA+g02>RS45!sd&5!sF13P!#Ky&0O2O1S46g02@;S47!sV&7!sV0g02hVg02j?S48g02kcS49!sP$S4:O1Q48Q49!#>P%!tR,0g02mES4;Q!sK%;!sK1OQ1Pg02o2S4<!sH&<!sH/!#Mw$!vV%=O2S4>O2S4?O2S4@!z@&|Q4@!z@@J!z@%!sN$1?Q3~Q4?!sW@N!sW%!sN$1?Q41Q4>!sW@R!sW$!sN%1?Q44Q4=!sW@V!sW%4Q4=g029D!{_/!#CB$!#d0,3S4A!z[0!#Cc$0!sG/!#[,$OQ42!y;'Q43!sG/CQ1?Q2a!yL,!x|&Q45!sM,!sk'6!xj'Q47!sD3g02Adg02CIS4D!sK&D!sK/!{00!yx$U!#bk$4EO4S4Fg02DmS4G!sb&G!sb,!xW'HO2S4IO2S4JO2S4K!xW%4AQ4K!vt@[!vt%!sN$1?Q4BQ4J!sW@_!sW%!sN$1?Q4CQ4I!sW@c!sW%!sN$!vn%4H!sW@g!#N>$aQ4Hg030a!sP=jg0051S4LQ2Ig032S!#5O0!#DY$!#5R'4MQ2I!|M%Q1Qf0O!#3z'1pO2S4NO3i2K1mpB012KQ2nQ1PQ4NO2Q2kg034GS4OO6Q4L!z20!#KI$!#\^82Lf0!#\I%i2L1g!t$$LS4P!sk+!x7'Q4P!v{$!s~'f=O6!sE'FO1fNO6!wt$fmfiQ!uf$Q!uE&!#]E'!xu$Q!s4%g036LS4Rf0O1!#>e$!uI%!#PH$!#Oo$!#OA${Q2zQ35Q31Q!#Nn$31Q34f]O4S4S!s3$7Q38Q39Q3:Q!#Kd&!xv%3S4TQ3>g0385S4U!#;6'4VQ2XQ12Q3vO2S4WQ3H!s7'y!#@@&S4X!s/'Y!u7&!sT%Zg038]S4[g0399S4\!s}%f1O3pB!#?y$M2Ha!uG$MS4]Q4ZQ4[!si'yO2S4^!#AK,MS4_Q!tj%3dO2S4`Q4W!sT'dO2!tg'w!tg,a!s/'b!t&&!tR%3d!tR,!tL'c!tL1wO2S4d!tL1eQ3?Q!#Mv-{O3S4fQ!#Mb&!#M'14QQ3!~%$g!#Lh/!#LC-!sA%KQ3Lf=Q2ng017lS4hg018RS4i!vi'O2Q4WeS4jO1S4kQ4af@Q!s3%lQ4Xp-0Q10Q3NQ3OO1Q!#Lr%Q3RQ!#L^%Q3T!#HO8!#Is9bg01>mS4m!sE7f3O6S4nO7S4o!#Je`gQ3^Q3g!#JG&4pQ3jO7O8Q3kQ3n!#He$!#HY$!#HP$!#HH$i2N4__p!#Fm$N!ur&1?Q3of1O2S4q!wA'r!#Gx0!s+$Nf0!#zN$cnt!y[&r!#H7/3S4s!#H/&O!#FI$22!s7$Oi2P!s7&!#F/$P!#HK$!#HEB!sR$>!#H:$!#H5H!s+$A!s+$B!s+$C!t>%i2Q!tO&1!s7$Q!tf'R!s=&3!s7$R!s+$D!s+$E!s+$Fi2S3PT!t,%S!s+$G!s+$H!s+$I!s+$!#8P$!#3z%Q4RQ4MO1S4tO2O2eQ2kQ!#6/&!#4]'2XQ!#4D$!vh$!#4EG!#4544TQ3>Q4VQ4YQ4]Q4_Q4`Q4bQ4cQ!|~+!|q:2XQ2m!x4&u!|q=u!#V6'!|I$Q!|Bx4nQ!#S^0!#RQ@g02UeS4vQ!#TE'!{]C!{U2f1Q3p!#5I$3q!wF&!{R8!$'8,cntO2!{T1!t0$;!y^%!s+$!{;~!{;9!s+$Q!tP-!z}6!s+$!zv=2XQ4!~+%!zf010Q1>!s+$!#p-$RQ1:f0Q14Q4RQ2kO!#T=,!#o'$rO2i2T1z!uG$T!#=00!si,!s{$4!{`'!si5!{n~!{n:1!#fs%cnt!tt$m!#Vf,4wO3S4x!|+=x!|+7!|%C!#\x@g00ihS4yg00g\S4z!#[+&]O3!{S&!{QAQ!#gO%0!wt%28f!#^r,!w8-3!#Xy0O!#5l$!{4~!{4~!{4,4xg00o1S4{!xD-0!z@2f0!z-1T!z-<!#D7-6O4S4|!#DM2^O4S4}!#DM>`O3S4~!z^E!#AN'|O3S50Q3Cg012KS51!#|0&g00Y;S5!#n2%Q1=!#|Z$53O1S54!s<&2NQ14!u^$=g00E1S55!#|p'56O!#i@$!xl$000g013LS57!sH'!#D3%!sS%8!{O$BQ2XQ2P!s:$O2S59!s`+43S5:!s`0!t_$2S5;Q1?!s7&2PO!$/h$P!sB$!#6h&g014ZS5<!se+5!#Ob$0Q56!uL$!sM+5@S5=!sM52PQ2N!sM/fS5>g016BS5?!ug,@eQ5@Q51!#m01Q!vM'!s>/!vT&Q55!#m^25AO!#mE$!t?'Q57!sx4!vM%@!un$o!vM+!#mH%Q5:!sW4!vD-1o!vD%!$7O$!vD+Q5<!s\4!vF+A!vF-Q5=!sO<1o!#oe,!sV+>Q5?!u]4CeQ5CQ51!$:%&!vE+!#vY&!v>&!$:I'5DO!#q?$!v7-!sc,!v0%=!uZ$k!v0+E!v0+!sP,!v%/k!v%&k!v%3!sU,!uz+D!uz1!sH51kQ1h!ul1!u3,FeQ5F!#8`5!$8B$4Q2t!st%1:Q1>!#>A&S5G!#3B%S5H!#8h;!sA%KQ3Lf>Q2nQ4hQ!#KW$!u|%Q58eS5IO1Q5EfEQ!s0%BfL!s0&9f=Q4[Q4ZfSf0f1!#4U%>Q4ZQ4dpB112>fTQ4jO1!#L<%!sR$X!sR4^!sR&Y!sR&Xp-0!#A;&!s%Eg01N6S5JQ3Og01NVS5Kg01OBS5!#sK$1QRS5M!s1%R;S5N!#q`$DS!#<,&5Og01SHS5P!sK%T1S5Q!s1&ZS5!#mi$6Q1BO1g01U;S5S!xD$N!s?$!#:R+7!s9'2O2O4S5TO3O2S5UQ!tW$Q!tR$Q!t;$OkS5V!t0%PTS5WQ!s%:g01Q3S5XO1O1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O2S5aO3!t;+Q!t6$Q5]O2S5bO3S5cO3O3O3!tc'P!s+$U!sN'ZO2S5d!sg0!sH2YO2S5e!sk%O3Q5K!uU2!sW'a!s>4!sf%WQ5`O1S5fO2S5g!ty6^O2S5h!t/,!tv/a!sK'[O2S5i!tv6aQ5d!sb'g01R\S5j!sj/g01U\S5kQ1!#vB'A!s%[L!#{x$!s$ES5l!z$%m!tu'!v9;WQ5fO1S5n!sV%oO3S5p!sU1!zN+7O1Q!zI&O!z<$OO4O3S5q!sv'nO2S5r!vb,!wY2!sN+_O2S5sO3Q!y3'O3Q5g!wD5!u42o!tf?TO3S5tQ!tM/!sM%tQ!t9%!s:%bQ5eO3S5u!tE>!|O+p!u?-!{,;!vw2r!y90s!s[@oQ!tU%!sE1g!tb$!s:1!yT%=O2S5v!x'-X!w{%wO3!sO1!$;e'!s%$!xz$!s$'2!se'XO2S5x!wE'O!{$,VES5y!#KA%!#H}%O3Q!$%:+biS5z!si$!s+-!$%L$8O2f4g01>OS5{Q10O1O4S5|f2!sR0!sA&f9!s\&=O2O4f6!s>'O4O4f1Q!t25!s^'=!s^&<!s^$5!s^,f3!t\0:O2f7!s2&;O2O4O4O4!#T8C!s=8g019WS5}!$$e[!x%$~Q4y!#]1+O6S60!#U1I`Q4yQ4z!#9?$iES61!v/$~Q!$'b%6Q1AQ2Y!xP%O3!s=0!#y}+62O1S63O2S64!#ML'O8!tR,!v1OQ!u3L!tZ+!#;D$65!uC+Q!u>3AQ2ZO1S66!u</AQ62!s`%7!u+O!#YI9!#b]8?O6!u<HCO2Q4vg039]S68!xO,3vO2S69g03:@S6:Q3!$;$$6;!$,O'!t~D!tL?!vL%!#RS%`!s/&5~!v^&65!vI,!w''<!~-%S6=Q65O3Q3^!sJ&2YO2S6>!#S:&!td_67!{70!sr`5~Q3^Q65!tfh4!tfm!zf/!zl38O2S6?!zg+62O2S6@O3S6AQ5~!w;%!sZ%!sW&BO2S6B!s4';O2S6CO3S6D!ulh!|f$!srM!#j{V]!uI$@!t1'!|[:@O6!#c;J!{?/6=!vT%6A!vY&!zc'O8!s$5!#l=BU4__x!#Ij$Ui2V4__x3!s4$Vi2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__x6!s4$Yi2Z4__x7!s4$Zi2[4__x8!s4$[i2\4__x!t>%\i2]5__x1!#rV$]i2^!s5$!#me$^i2_!s5$!t]%_i2`!s5$!t^%`!s+$Ni2a4__p!sI%a!#KVOQ53g01;hS6!#PQ%S6!#`M%f1!#QT'f=O2S6Gf9!#QJ,!sM+3Q14Q6Gf;!sC-1?f?Q2Xf<Q!$3|$!#Oe'!sT%1=Q1:f4f5!#>h$f4O2f8O!#Yy%f!#Yx$!sY$=f6!s=+>!s=,!te%!th$:O2f;O2!#Pb&f=f>O!$Tn&0f9Q1:f>f?O2!$%b%!$:{+=O2fG!th-Q14f:!tk,;f<!#dp&!#Qd%6G!t%%f?!$W/3!s+S!#j-&U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#Q7$_!s+$`!s+$N!s+$af0Q4rQ3tQ5DQ5AQ3sQ1oQ1kQ!$N{'Q2oQ1!#sd+szc!$h=$!#WZ-hfIfOp+01Jp+029p+02=p+02Ap+02Ip,4FITNp,3STR!#ky%!#a]$!#ck-Qi2b2z!$=m$b!s+$!#be$C!s8-?i2c2H6!s2$ci2d3H1!#u+$di2e3H2!{t%ei2f3H1!|8%f!$=dDg3H1!|s%gi2h3H1!}6%h!s`CQ5Hei2i3H1!t`%ii2j3H15!s3$ji2k3H14!s3$ki2l3H1!#nf$l!u$'m3H1!#fk$mi2n3H1!s~%ni2o2H!$>w$oi2p2H!#3p$pi2q2H!#4&$q!uy'r2H!t>%ri2s2H!t=%si2t2H!t<%!$C=$<!s+$=!s+$?!s+$@!s+$!#fzx!|,,!$bN%Q2^!$RX&bQ2tO4O3!#[e%!#Za&e!#g@+!s:-4wf0O!v{%@!#n{6t!#nw5!#pK+2lfW!#pR5=f0!#h=C!#oEv1Q1=Q1>O2S6!#]E<6H!#x59!#7D/5JQ3OQ5KQ5xQ!#US&g03:^!sC$x!#O10dQ5xO3!s'$!#OL2dQ5e!s:,!s4%!sL%y!#NL8!#L]/2O2S6If1!s5&3O2S6JO4S6K!#LbC!#BwE<!$&/&6L!#?@Zb!#>n:5O6S6M!#@A~!#E-'S6N!tT;6O6S6OO7S6P!#@JH!v8&!#DC'`O3S6Q!#@B/!#|lEU!s+$V!#>D$!#><9!|5$!xN$R!#;I11!#<i$!s<23O2!#<d$!{K%:Q1=!x~%S!#;>9!#:l6!#:0/1N!$z~/!#9s++01gp+02C!#9@%!uW%!#~;~!#~;~!#~;'!#4Z5!#jV$jf!#T|$!#k#%012TS6T!sP':!v4%!sH%6Tg03;G!s9/1>g03;gS6UQ!%-R+!#5r82XQ28!#zE%9O2p+01kO2!$O\%3IO2S6V!#67~!#67$!$:x&IO2!$:u,I!#uh'!tR%1000S6W!#Dh%!$:r/I!$:r2!$:o/!se,!z'$M!$0]88Q28!v4$9O2S6Xp+02!v~$VO2!#7`;!s^%!sS%B!sS-KQ3Lf;!#lf$6WQ4lQ4afC!$:V$6Y!#ly8!#8-%!#fU/Q5vQ5dO3S6Z!s='eQ5xO3S6[!#7X%!#7V;!#7\-4O2S6\f2!#]\,1Q6J!#]?E!#4IE?!#Or`6O!#],C!$`m+MO2S6]!#X=h!$<s$!#UcL!#8f\<!#R%A7O6S6^!$6AKh!s+,6Q!v8'!zt$_O3!#Z#$4vQ!#\#$69Q6:Q1DO1!#]l,!#9,WW!#93?!#96&3O2S6`Q1?f5Q11f1!wy$!#8s%2f3!#9;35O2S6af8!~J%!};&:Q1=!zr%b!uO$f5O!}|2!#MAN!#9Y0@!#9Y3!#Ku$!#9^&jp+02Fp+02H!#9c%:!v5$;i2u!$?R%!#H?$u!#8J,B!#9t~!#9tMui2v!ts&!#J@$v!s+$!#:3Tp+01i!$9@4p+01k!wY%!#Gv'p+01h!#:j7!%'rE!$P#&!%'u%S6cQ!%'j/8!#Iu'f4!$#x%S6d!tP$O!%7B'4Q6d!#@-$9O2!%+0A!#:i%!tV%!t<$g03<I!$bK<f3f2f1O9!tc$!$Y7$Uf3p!%/s$6e!s7$xf2Q40O!{D&52Q6eO1!up3!%/J+f3!%-d,!%:t$2O2!$XR$!t504!t5'f!t5&3!t52f!t5@4!t543!t5%Q!%;b45O3S6gQ26O2!w</!x9$!w;$hO2S6i!#3n%j!wC0iQ1>!wD&S6kQ6gO2O2f0!u>,5!u>'l!u>&4!u>-!sI%6!sI'm!sI&5!sI$!tx67O3S6n!tx%!tW'6kQ6n!y3%of!#A|$Uf8!sy'p!zU$Up,1p!v>$!zP<0!zP1!vR%!uL$q!%?W41O3Q2L!s>&xf;!t~/27!ti/!zP/i2w2Hf!zJ$wi2x3H!%>k%!$}Y$1!tk=!u4$!tm68O2S6r!tm+2L!%5@$6s!tf&:!tf$g03>ES6t!tk$V!tk$S6u!tn'NO2!$<3>!sr&0Q2}Q2LO1S6vQ6vO3S6wQ!%$m>33Q2LQ6v!%#W%6vO2S6x!s:&6xO<f5O4Q6w!$=%/CO4!$=<2k!s9%36!tL$!#C[&vO2!$=L;nO3!$=ILp+01KO3!#To;4!%,V$!|$,!s8&1=O2S6yQ!|%%z!{f&{O2S6|!#UB<|!$EK:1!$EN4!#CI$6If1!#C?+S6}!$EcH!#q~'!#>_$26O2O3S6~Q3^!#>{%!#rN15~O3S7!#nE365O3S71Q3gO3O3S72Q6_O3S7!$FOH!#?,$Q!#>a+4f!tZ%S74!vm+!#L\%S75!#f-+1O2S76!#8B&77!v}%78!|W$!#>''f!%1h%p,1XO2S7!#_$$!#P#~!#P#Ui2y5cstr!#a-$y!s+$!#=%5i2z3Hf!t+%z!s+$!#_N=!#_K5!uz$4S7:O3S7;!zo1Q7;!w%&<!zn%7=!vo&>O2eQ6ueO3i2{2_!${U${!s+$w!s+$xf9f0f7f6O8!v781!v7/!sF$0O1!#:?&l!#:??5!#:?34!#:?%!se&m!se@6!se45O2O3Q6of0!se$p!se@9!se-6rO3Q4{!$ps-1}!sb>;!$j/$!tC$:O!#TS&L!#98+3O1fDO6!si>:!$q}-6Q6qO3p+01Jf;f:f0f8O4!#;C5;O3S7?!|O&@Q!%QX':Q7?!#>}'!sY1<O3S7A!x}&!sV-A!sT8=O3S7B!t/&CQ6{!#>$/z!#>$,7DQ7B!#>$&1Q7C!t+%!#9Z$!sy/>O3S7E!#=G%{O2S7F!sW$DQ7EO2S7G!#9r>!#<c1BO3S7HQ1bO!$Ji'}Q7HO1S7IQ2}Q1bO1S7JO3S7K!#::B7HQ7I!#::%7IO2Q1bQ7J!s7'JO2O<f?O4Q7K!#:+/E!#:?4m!#:?%!#:+$6!t},FO3S7!#:R+2}Q7LO1O2!#:Q&6!u#$!sD&7JO2!#:d-21!#:dRN!#:d>!wW,RO3!wT,!#:H;!s[2W!s[3!#:b9!#:e5!#gBa!#:Q-65Q6_!$YB+!#S6G!#;9:65!#~H%!#;61<O3!#;3%!t:/!#S6NQ!#Rs-74!%4o%!#Kz'14f1!#7E0f!#y4,S!#;:%!sW&!#R?:!#;@-!wl,]O3fOO!#QW$!#;L4t!#;R$!#;LG=!#;R$!#;Ln|5cstr!#wc$|!s+$!#;R;!s+$!#;K;!#6m%!#9`%!#4}$BO2g03>_Q7FQ7G!#3S510!s%9!#_^8!$@1$9O2S7M!s:'Q!s+$!$CW$A!$CW+O2S7N!#pU%!sk0!s`+7NQ5w!#q@4!$A='IO1S7OO2S7P!sB'!$A5$\O2S7Q!t&7!sc,AQ1<!$<A$S7R!sD'e!sS'h!$Cn,d!#CG$S!tw5P!s^-b!sE5!s}/i!tY>!$CR$D!$CK+!s\+w!s{Ax!sE>wQ!u$7!sE-!ta'!s?5!$Dg3!s$'!#dhF5|f2!#dm%6O2!$Ct,!s:%5O2S7Tf3!s5&7!$CA$!#5?_!#4Q-3`Q6@!#40%!#az0!$8veC!s}+71!s}g!#dx%C!tqn1!x;$1Q6?O3!$:E16>Q6BO3S7U!t>g6@Q4yQ!srM!#g+\!#jF&S7V!taB?Q3^!$uu,!#g>O!v^%72Q71!yU7!$:<L!#:o-!s+$!#g#$X!s+$Y!s+$Z!s+$!tK$!s%9!#Dg%f0!#`,'f!#;J+8!#`>$!#OU$2O2S7W!sB&2f!#E~%14Q1:Q6b!#y^$!$6x%8f!#<8%OQ10f8Q1:f9!#HS$!#h&18!sk$f8Q3d!#ae0!#<b$6!$aV+!tQ$7O2S7X!#<l&7X!u$'8!$7,K!$6mOf0p+02=!$63/!#hj2!#=o+BO3!#>-+f4p+02;p+02<!$6#6!#=+$;!#<,4!#<#-!#O#,211000!s'$!sN$!#K@&7@Q7>!vW/7=!#Iw+!#K8%e!sR,!#^1,!sB&i2}3Hb!$3[$}!tI$}i2~2NE!s2$~!#PXF!tu?!sL$!#Q\%!s+$!s^%1!#|H8g005OS7Yg0077S7ZQ2]!#_4$Q2LO2S7[!#h=/0!#Vy'\!#Bh%g00>US7]Q12O1!#},&!${3~!${37!#\~'[O2S7^Q6{O3S7_!#I=;!sA%!#\_I!#\JZ[O2O3S7`Q4yQ!#[_W!uP&f!sr%S7aQ78O3!|a/Q!#Zz~!#Zz\!s+$!#pnN7_Q4{Q10Q7!%qH$OQ7YQ!zK/1bO2S7bf0O2Q!z'34L!sT+Q2G!sQ&cQ7^O2Q7Y!ss%f0!s],i301cpB0130!zg<!${\$!${L4!${<F50!zg@!uZ$:Q12Q1>!|Z%dQ7^O3S7e!zn=e!zn|7`!$RG&gQ71O3O3!zn$`!zn]Q7a!uW&76!#9+$a!zt~!zt~!ztDe!zt'd!zt07c!zf7g03?9Q12!%&xG7!#YF4_!#YF/!#lL3a!#XfNf}O3S7!%E?>1!%jj$!$xo$O2S7!%EJ<7gf!%;Wn!%D4D4p!#HHF3!{%'S7h!%;UQ!%Cz'!#BV$1O2S7i!#Vt5NQ!%Cc&!y^-!{0~!{0{O2Q7^!$J?,7ZQ7bQ7^O2g03AFQ7^!#6#~!#6#25!$/5%p,1X!tS$S7jQ2XQ7^!s4$O2O1S7k!zM=k!zMY!$m9:!%B~<!zB?7`Q4v!#6E+O7O6!%BnR2XQ7aQ7aO2O2Q!$[g&!z</f0Q7j!#rC$!sp$!zD~!zD~!zD-O6Q6{!$Q_-!#>F4!#gk%Q7:O3O2!#HX$!#6g'e!#7&,[!#HH$!sB-!#F~60Q1!#l\'4Q76p+01m!#NT-2XQ55!#N1$f3Q12O2Q!#NP$=O2!$wT2!s%83cO1!s$9S7l!#M[0i313offpB113!$0b'!tp7l!#K4&1>O2!uG'2Q!$EQ$!t}$f0Q6S!tu'!t6%!#Ab&10Q7W!sR+!$G:&!sJ,S7m!$G:'!#eY%S7nQ!s<'f!t6&f0!s~/!#:rF8O4S7o!#:u2`O4S7p!#:x>bO3S7q!#:{M~O3S7r!%OI9fC!u-$!$ET=fH!sH+!$V=B!s%%!#d[17Q!s/&!$E6/!#_f$v!#_f,!#_VG!$|#%2Q6\O4S7s!$|M+!s@&3Q7T!#_Kc!#lp/QQ6B!#Xt-!#lr'>!#mz5!t;9!$Vh[6^!#[LA>!ta$!$F'pB!#]}`!$W><8!$p\L3`Q4v!#PH%7l!&$D+!#]-f!$E5=0!#3a+!#[6$0!$W<&9O2!#3I$!$EO$7Q11f5!$EO07O2Q1?Q6af:O2Q2Xf5Q!#5%2!#[XW!$E22!$Dz,!#[Q1fNfL!$E68!$e~$!#K$~!#K$~!#K$&55Q7nQ1=O2g03CTf2Q1=!#6j;!#6Z$!#6J4!#6:F!#6,8g03D4!%L2'7t!#BR<t!#QV7!$6y3!#4b$!#QUH5~g03DP!$~K,!{h:!tL$!s1$!#A7~!#A7~!#A7&3O6Q7WQ6U!#f{%O6!}O$!#?Y$g03E7Q7W!$/?$hg03EXQ1>O1O6i322OFpB0132i332O0!s2$3!s+$!#a/9Q1WQ4EO1S7u!$AK%4EQ4F!&\#/4EO4S7v!$5f+2LQ7\O4!%y[&!$Ai'4E!sJ$UQ10p,2mmQ12O4O2S7w!#aI~!#aI@6yQ14!s+$!#iB%g01KnS7x!%Bx$C>!&Ed%!#j8&Q!s@$f0Q3v!s1+!#yA%7O1!sF-19!sF/62!sA/5Q2Y!s611B!s62;!s6-26!sq03!sA/[!s\0C!sl26Q25O1S7y!s>463O1S7z!s>166!uW/I!sY27yO1S7{!sq41A!st$O1S7|!t656!v415Q1!ye$}!t'3{!sN46Q7|!s;61A!s{&S7~!sC2F!sS7!t$%S80!sC8!t0$S8!tJ6~O1S8!w}21G!sN480O1S83!s>51!u24AQ82O1S84!s>2H!sc53O1S85!u$7!s~%S86!s[54O1S8!zb/7O!tN35!vo686!tx77!s;4J!t]5!t`%3!#Kp%88!u#8!ws%89!se;4!se':!sH2K!ty58!u679!s;7:!s;1M!s1,2Q12i341nn011340002!#pO$K!s7R1!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7~!s7KS8;O!&2U$O2O3S8<!#D%;!sA%!#nYq70Q4yQ72!#nCZ75Q77!#n30f0Q8;!#^kU1!#DZM1!#J9~!#J91!u_&<Q6z!#^7%10Q2R!s5$S8=eQ8=!#n\%2!$<K$OQ!#Cp1!#C_0f0!#C^2!#CC+g03F9!$fL3!&;H-p,2S!%#-%fvQ4{Q2IQ2k!&'[%12Q2j!&8|$!sv$K!${t21!$ip,!#h8~!#h82!%r9%>O2S8>!{H=>!#gw=!#[K:5dQ!$yDD7s!$y$I!#YFE!$8ME>!#Zr+QO!$84e!#Y5%!%P_J!%0kJ3gQ4vQ!%0]1!$vX[!wm26R!$6#%4!$0~%!%0;&!$uf$!$5B04O2S8?f7!%%j+bO!$v,Yf0Q4rp+02G!%0\<hp+02E!#Wq$!#Wl$!#{n~!#{n~!#{n02lfXO6Q4MQ4OO6O;Q6z!#lS1!#4G>Q7=!#4H6e!s_E6i!s_9!#Rn$g03H!&uP$FQ3{!&Ur%S8!&i3%Q8@Q2H!s2%g03HK!$t{<!sa%7fyO4Q!&Gd6g03JFS8A!#5X$Q2XQ!s2%!%Mt%!#5i%!#R~Y!#5A,!#5Y-!#R~@!&a:+Q3s!{T'O2S8B!tn&B!tj&S8C!#5m<C!#5m/X!%0_$Q1!&D#o!#dcF!%_P7!sw:!&fzD!sw1!#3}BQ1!&Cr%!#ox$!%S6&?Q3rQ!&;Q%!xS&!#3%+f0Q3sfo!#w[~!#w[~!#w[0!yc,8A!&C$$8D!y[&D!ur&!&C38!|+-KlS8E!|+-E!|+~!|+T3sO2S8F!ti&F!|#+G!|#=G!|#W!&Kw\!&oN'`O3S8H!#GZ'!sa?8H!|H3!{MG!v6'f0f0O2S8!%>K%8I!{L,!{F'!&;C~!&;C~!&;C1!{D,E!{D&J!uj&J!{DKMRS8K!{D-!s2$!&SL%!{Da!#dJW!&Zq'!&+{'2X!s3'!td&S8L!{C=L!#lXX!{E]]!{7H3]!{7$9!{7D!u8$!s1$!zZ~!zZ~!zZ7K!zZ&M!yy&M!x7&!zZDO;S8N!zZ-!s2$!%K/%!#_T$7zO1S8OO1S8PO2S8Q!zu|!%K5$8P!%K5-!s4$!#HI$8QO2S8R!#<7$S8S!#C,%!%K8-8P!%K8?8Q!#<v/M!#uQ&!$@U>8RO2S8T!{u=T!{u/8S!#8:%6Y!{{^!$@,E!%Dx18O!%Dx-!{a>T!{a0!%Ac-!{g~!{gP!tb%!%AXT!{s,N!{s&U!{:&U!xg$!&[z;3!{v/PbS8V!{v-!s2$Q3E!#C\&!#Y\$!s=&7}!&vT,!&T-'2O3!zp'!|h&!s$%!#89~!#89823!s5&!to$!'5Y$!u&2t!t~0U!#8K$WO2S8XO2S8Y!{^=Yf!$55E!%698!%6?'3!%RX/!s=&J!s=/O!$lja!$/{,!x3$!|0%S8Z!#WRB7h!#Xh_!%T3%@O!$2w_7VQ!%dJ-g02Q2!sfPhQ8ZO7Q6O!#Y<[!$2Y9!#L[$EO2Q7i!|K$=!%bi&8?f6O2!|e/!s@$2Xf4!|V&!$fyA!#Y:6!$2/+8XQ4r!#Y842scf8f9!%bq$!#Y1V!#fd~!#fd^!vf-Q8V!#50%[!#4L%[!#4H4[!~@%8W!#5H/OM!u?${i352PTpB0135!uK+1!#7^4012@i362PA!sR$6!sRE72PG!sR$7!sRE82PR!sR$8!sR?!wK+{i393PF4!sY$9!t,E:3PF!$-x$:!sS'1!sS<;3PF2!sS$;!t$E<3PF1!sS$<!u0Ci3=2C!t#%=i3>2C!s^%>!#;tA@i3?3ST!y+$3?i3@3TTK!s`$@i3A4TOLD!s4$A!uP+0!t{;B4TNO!wZ%B!u~EC3TG!~J$3C!u~ED5TPEN!tX%D!sUEE4TP16!sT$E!sTEF3TP!$4,$F!sSEG4TRE!u[%G!sTEH4TREC!sT$H!sTEI3TMS!sS$I!x\EJ3!w3'Ji3K2S!w{%K!t4EL4SPA!w@%L!sTEM4SMO!w?%M!sTEN3S!w>&N!sSEO3IDX!sS$O!sSEP3B!t$&P!sSEQ2B!x?%Q!sRER5Skind!sU$R!sUES4Sreg!sT$S!sTET4Smem!sT$T!xAEU3SZR!}?$Ui3V3FI!#67$Vi3W2RQ!s2$Wi3X3req!s3$Xo").
Qed.

(* [comment removed for export] *)
Lemma ntF_span_cells o : X + 16 <= o < X + 16 + 16 * szc - 4 ->
  (r_cells (get_shadow stF (fst b))) !! o = (r_cells (get_shadow st3 (fst b))) !! o.
Proof.
  intros Ho. pose proof szc_range. rewrite ntF_cells. apply ntT_cells_other.
  intros [E|[E|[E|(j & Hj & E)]]]; try lia. assert (j = 0 \/ 1 <= j) as [->|J1] by lia; nia.
Qed.

Lemma ntF_span_hav o : X + 16 <= o -> (r_hav (get_shadow stF (fst b))) !! (o / 16) = (r_hav (get_shadow st3 (fst b))) !! (o / 16).
Proof. intros Ho. apply ntF_hav. pose proof X_mod16. Z.div_mod_to_equations. lia. Qed.

(* [comment removed for export] *)
Lemma ntF_rdv13 o :
  (r_cells (get_shadow st3 (fst b))) !! (X + 13) = None ->
  (r_hav (get_shadow st3 (fst b))) !! ((X + 13) / 16) = None ->
  (r_havp (get_shadow st3 (fst b))) !! ((X + 13) / 4096) = None ->
  rdv pans_mem o stF (fst b, X + 13) = 0.
Proof.
  intros HC HH HP. pose proof szc_range. unfold rdv. cbn [fst snd]. rewrite ntF_cell_read_other by lia.
  rewrite ntT_cell_read_other. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; nia. }
  unfold cell_read. rewrite HC, HH, HP. cbn. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma ntF_unknown off h : 0 <= off ->
  cell_read (get_shadow stF (fst b)) off = Unknown h ->
  grp_hdr_cov stF (fst b) off
  \/ (cell_read (get_shadow st3 (fst b)) off = Unknown h /\ ~ (X - 3 <= off < X) /\ ~ (exists j, 0 <= j <= cnt /\ off = X + 12 + j * (16 * szc))).
Proof.
  intros Ho Hc. pose proof szc_range as SZR.
  destruct (Z_lt_le_dec off X) as [L|GE]; [| destruct (Z_lt_le_dec off (X + 12)) as [L2|GE2]].
  2:{ left. change (fst b) with (fst p). apply smg_grp_hdr_cov; [exact SC|]. unfold p. cbn [snd]. lia. }
  all: right; rewrite ntF_cell_read_other in Hc by lia.
  - destruct (Z_lt_le_dec off (X - 3)) as [L3|GE3].
    + rewrite ntT_cell_read_other in Hc. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; first [lia | nia]. }
      split; [exact Hc|]. split; [lia|]. intros (j & Hj & E). nia.
    + exfalso. destruct (ntT_cell_read_hdr (X - off) ltac:(lia)) as [v Hv]. replace (X - (X - off)) with off in Hv by lia. rewrite Hv in Hc. discriminate.
  - destruct (Z.eq_dec ((off - X - 12) mod (16 * szc)) 0) as [M0|M1];
      [destruct (Z_lt_le_dec cnt ((off - X - 12) / (16 * szc))) as [QB|QS]|].
    + rewrite ntT_cell_read_other in Hc. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; try lia.
        assert (j = (off - X - 12) / (16 * szc)) by (subst off; replace (X + 12 + j * (16 * szc) - X - 12) with (j * (16 * szc)) by lia; rewrite Z_div_mult by lia; reflexivity). lia. }
      split; [exact Hc|]. split; [lia|]. intros (j & Hj & E).
      assert (j = (off - X - 12) / (16 * szc)) by (subst off; replace (X + 12 + j * (16 * szc) - X - 12) with (j * (16 * szc)) by lia; rewrite Z_div_mult by lia; reflexivity). lia.
    + exfalso. pose proof (Z.div_mod (off - X - 12) (16 * szc) ltac:(lia)) as DM. rewrite M0, Z.add_0_r in DM.
      pose proof (Z.div_pos (off - X - 12) (16 * szc) ltac:(lia) ltac:(lia)) as QP.
      pose proof (ntT_cell_read_zero ((off - X - 12) / (16 * szc)) ltac:(lia)) as Hz.
      replace (X + 12 + (off - X - 12) / (16 * szc) * (16 * szc)) with off in Hz by lia. rewrite Hz in Hc. discriminate.
    + rewrite ntT_cell_read_other in Hc. 2:{ intros [E|[E|[E|(j & Hj & E)]]]; try lia.
        apply M1. subst off. replace (X + 12 + j * (16 * szc) - X - 12) with (j * (16 * szc)) by lia. apply Z_mod_mult. }
      split; [exact Hc|]. split; [lia|]. intros (j & Hj & E).
      apply M1. subst off. replace (X + 12 + j * (16 * szc) - X - 12) with (j * (16 * szc)) by lia. apply Z_mod_mult.
Qed.

Lemma ntF_shadow_other q : q <> fst b -> get_shadow stF q = get_shadow st3 q.
Proof.
  intros NE. unfold stF. rewrite (smg_shadow_other nt_stT sc cnt (cnt - 1) mm p q) by exact NE. apply ntT_shadow_other. exact NE.
Qed.
End NEST.


End CANSEC1.
End ASlot_M5P.

Module ASlot_M5D.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_entry. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. Import MM12.F_mm_syscalls.
Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. Import MM14. Import MM14.MallocKit_A2. Import MM08. Import MM08.AllocSlot_iface. Import MM08.F_malloc_join. Import MM12. Import MM12.Malloc_iface. Import MM08.F_malloc_bigw. Import MM07. Import MM07.F_malloc_big.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_AS. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W9. Import MM08.ASlot_W10. Import MM03. Import MM03.ASlot_W12. Import MM04. Import MM04.ASlot_W13. Import MM03.ASlot_W14. Import MM06. Import MM06.ASlot_W18. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_I. Import MM01. Import MM01.ASlot_M0. Import MM01.ASlot_M2. Import MM01.ASlot_M3. Import MM01.ASlot_M4P. Import ASlot_M4. Import ASlot_M5P.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Lemma malloc_fp_widen st0 stA stB lo sp sp' a :
  sp' <= sp ->
  (forall rid r, (s_regions stA) !! rid = Some r ->
     exists r', (s_regions stB) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  malloc_fp st0 stA lo sp' a -> malloc_fp st0 stB lo sp a.
Proof.
  intros LE HR H. apply (malloc_fp_mono st0 stA stB lo sp a HR).
  destruct H as [[X|X]|X]; [left; left; lia| left; right; exact X| right; exact X].
Qed.

(* [comment removed for export] *)
Lemma slot_ok_N st g b r idx n N :
  slot_ok st g b r idx n -> get_stride (get_meta_rec st g) = N + 4 -> 0 <= N -> slot_ok st g b r idx N.
Proof.
  intros SO STR N0. destruct SO. constructor; try assumption; try lia.
  intros off O0 OF. apply so_q16; lia.
Qed.

Lemma outside_app' W1 W2 a : outside (W1 ++ W2) a <-> outside W1 a /\ outside W2 a.
Proof. induction W1 as [|[lo hi] W1 IH]; cbn; [tauto|]. rewrite IH. tauto. Qed.

Lemma arith_prog_dec a c s n : 0 < s ->
  (exists j, 0 <= j <= n /\ a = c + s * j) \/ (forall j, 0 <= j <= n -> a <> c + s * j).
Proof.
  intros Hs. destruct (Z.eq_dec ((a - c) mod s) 0) as [M0|M1].
  - pose proof (Z.div_mod (a - c) s ltac:(lia)) as DM. rewrite M0, Z.add_0_r in DM.
    destruct (Z_le_dec 0 ((a - c) / s)) as [L0|L0]; [destruct (Z_le_dec ((a - c) / s) n) as [L1|L1]|].
    + left. exists ((a - c) / s). split; [lia|]. lia.
    + right. intros j Hj E. assert ((a - c) / s = j) by (subst a; replace (c + s * j - c) with (j * s) by lia; rewrite Z_div_mult by lia; lia). lia.
    + right. intros j Hj E. assert ((a - c) / s = j) by (subst a; replace (c + s * j - c) with (j * s) by lia; rewrite Z_div_mult by lia; lia). lia.
  - right. intros j Hj E. apply M1. subst a. replace (c + s * j - c) with (j * s) by lia. apply Z_mod_mult.
Qed.

(* [comment removed for export] *)
Lemma errno_lit5 (tp : word) : tp = Z_to_bv 64 0x1a668 -> errno_addr tp = 107972.
Proof. intros ->. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma meta_slot_mono stA stB g :
  (forall a, is_Some ((s_areas stA) !! a) -> is_Some ((s_areas stB) !! a)) -> meta_slot stA g -> meta_slot stB g.
Proof.
  intros HA (ar & arr & kk & Ha & Hk & E). destruct (HA ar ltac:(rewrite Ha; eexists; reflexivity)) as [arr' Ha'].
  exists ar, arr', kk. auto.
Qed.

(* [comment removed for export] *)
Definition nreq (sc cnt1 : Z) : Z := UNIT + cnt1 * (UNIT * size_class sc) - IB.
Definition ncls (sc cnt1 : Z) : Z := size_to_class (nreq sc cnt1).

Lemma nest_class sc (SC : 0 <= sc < 48) cnt1 : 1 <= cnt1 <= 32 -> size_class sc * UNIT * cnt1 + UNIT <= 2048 ->
  nreq sc cnt1 = size_class sc * 16 * cnt1 + 12 /\ 0 <= ncls sc cnt1 <= 26 /\ 16 * size_class sc * cnt1 + 16 <= UNIT * size_class (ncls sc cnt1)
  /\ sc < ncls sc cnt1 /\ 0 <= nreq sc cnt1 < 2^32 /\ nreq sc cnt1 + 4 <= 16 * size_class (ncls sc cnt1).
Proof.
  intros C1 SM. pose proof (size_class_range sc SC) as SZR.
  assert (E : nreq sc cnt1 = size_class sc * 16 * cnt1 + 12) by (unfold nreq, UNIT, IB; lia).
  assert (QR : 1 <= size_class sc * cnt1 <= 127) by (unfold UNIT in SM; nia).
  pose proof (stc_q_eq (size_class sc) cnt1 SZR C1 ltac:(unfold UNIT in SM; lia)) as EJ.
  assert (EJ' : ncls sc cnt1 = stc_q (size_class sc * cnt1)) by (unfold ncls; rewrite E; exact EJ).
  destruct (nest_class_props (size_class sc * cnt1) QR) as [J1 J2]. rewrite <- EJ' in J1, J2.
  split; [exact E|]. split; [exact J1|]. split; [unfold UNIT; nia|].
  split.
  { destruct (Z_lt_le_dec sc (ncls sc cnt1)) as [L|GE]; [exact L|]. exfalso.
    destruct (Z.eq_dec (ncls sc cnt1) sc) as [EQ|NE]; [rewrite EQ in J2; nia|].
    pose proof (size_class_mono (ncls sc cnt1) sc ltac:(lia) ltac:(lia)). nia. }
  split; [lia|]. nia.
Qed.

(* [comment removed for export] *)
Section LEVEL.
Context {R : Type}.
Variables (f : nat) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (st0 st : mstate) (LB : list block) (lo sc req : Z) (errv : word).
Hypothesis AR : AREACH st0 LB.
Hypothesis IS : IST st0 st.
Hypothesis ER : ENTRY_REL st0 st.
Hypothesis AC : ALLC st.
Hypothesis SC : 0 <= sc < 48.
Hypothesis RQ : 0 <= req < 2^32.
Hypothesis FIT : req + 4 <= 16 * size_class sc.
Hypothesis TK : ticks_ok st.
Hypothesis UA : unk_agree st o m.
Hypothesis BL : brk_link_ps st s.
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - AS_STACK (S f).
Hypothesis GP : gp = Z_to_bv 64 AGP.
Hypothesis TP : tp = Z_to_bv 64 0x1a668.
Hypothesis A0 : a0 = Z_to_bv 64 sc.
Hypothesis A1 : a1 = Z_to_bv 64 req.


End LEVEL.


End CANSEC1.
End ASlot_M5D.

Module F_am_K2.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM14. Import MM14.MallocKit_A2.
Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
Import MM13. Import MM13.MallocKit_B. Import MM12. Import MM12.MallocModel_B. Import MM07. Import MM07.MallocKit_B2. Import MM14. Import MM14.MallocKit_B3. Import MM07.F_ntf_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

Module A2 := MallocKit_A2.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma area_in_live : forall st a ar r x, regions_wf st -> (s_areas st) !! a = Some ar -> (s_regions st) !! (fst a) = Some r ->
  conc st a <= x < conc st a + 4096 -> lr_lo r <= x < r_base r + round_up_pg (r_len r).
Proof.
  intros st a ar r x WF Ha Hr Hx. destruct (area_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & _).
  rewrite Hr in Hra. assert (ra = r) by congruence. subst ra.
  pose proof (area_lr_lo st a ar r WF Ha Hr). lia.
Qed.

Lemma group_in_live : forall st b gh r x, regions_wf st -> (s_groups st) !! b = Some gh -> (s_regions st) !! (fst b) = Some r ->
  conc st b <= x < conc st b + 9 -> lr_lo r <= x < r_base r + round_up_pg (r_len r).
Proof.
  intros st b gh r x WF Hb Hr Hx. destruct (group_conc st b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & _).
  rewrite Hr in Hrb. assert (rb = r) by congruence. subst rb. rewrite (lr_lo_group r Krb). lia.
Qed.

(* [comment removed for export] *)
Definition clear_range (st : mstate) (lo n : Z) : Prop :=
  forall rid r x, (s_regions st) !! rid = Some r -> lr_lo r <= x < r_base r + round_up_pg (r_len r) -> ~ (lo <= x < lo + n).

Lemma clear_range_of_ranges_free st lo n : ranges_free (live_ranges st) lo n = true -> clear_range st lo n.
Proof.
  intros RF rid r x Hr Hx Hin. pose proof (In_live_ranges st rid r Hr) as HI.
  unfold region_live_range in HI. unfold lr_lo in Hx. unfold PGSZ in HI.
  destruct (r_kind r); (pose proof (ranges_free_In _ _ _ _ _ RF HI); lia).
Qed.

(* [comment removed for export] *)
Lemma image_clear_of_ranges_free st lo n x : s_reserved st = agent_reserved -> ranges_free (live_ranges st) lo n = true ->
  0x10000 <= x < 0x1b000 -> ~ (lo <= x < lo + n).
Proof.
  intros RS RF Hx Hin. unfold live_ranges in RF. rewrite RS in RF.
  pose proof (ranges_free_In _ _ _ _ _ RF ltac:(apply in_or_app; left; left; reflexivity)).
  pose proof (ranges_free_In _ _ _ _ _ RF ltac:(apply in_or_app; left; right; left; reflexivity)). cbn in *. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma round_up_pg_aligned x : x mod 4096 = 0 -> round_up_pg x = x.
Proof. intros H. unfold round_up_pg, PGSZ. change (4096 - 1) with (Z.ones 12). rewrite Z.land_ones by lia. change (2^12) with 4096. Z.div_mod_to_equations. lia. Qed.

Section GROW.
Variables (st : mstate) (m : mem) (rid : N) (r : region) (off : Z).
Hypothesis Hr : (s_regions st) !! rid = Some r.
Hypothesis NK : r_kind r <> RKGroup.
Hypothesis LEN : r_len r = off.
Hypothesis OFF : 0 <= off.
Hypothesis OAL : off mod 4096 = 0.
Hypothesis RF : ranges_free (live_ranges st) (r_base r + off) 4096 = true.
Hypothesis CEIL : r_base r + off + 4096 <= ATOP.
Hypothesis RPOS : forall q rq, (s_regions st) !! q = Some rq -> 0 < r_len rq.
Hypothesis UNIQ : forall q rq, (s_regions st) !! q = Some rq -> q <> rid -> r_kind rq <> RKBrk.

Let r' := mkRegion (r_kind r) (r_base r) (off + 4096).
Let st' := set_regions (<[rid := r']> (s_regions st)) st.

Lemma gr_eq : upd_region rid (fun rg => mkRegion (r_kind rg) (r_base rg) (off + 4096)) st = st'.
Proof. unfold st', upd_region, get_region. rewrite Hr. reflexivity. Qed.
Lemma gr_regions : s_regions st' = <[rid := r']> (s_regions st).
Proof. reflexivity. Qed.
Lemma gr_lookup_inv q rq : (s_regions st') !! q = Some rq -> (q = rid /\ rq = r') \/ (q <> rid /\ (s_regions st) !! q = Some rq).
Proof.
  rewrite gr_regions. intros H. destruct (decide (q = rid)) as [->|NE].
  - rewrite lookup_insert_eq in H. left. split; congruence.
  - rewrite lookup_insert_ne in H by congruence. right. auto.
Qed.
Lemma gr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. intros. rewrite gr_regions, lookup_insert_ne by congruence. reflexivity. Qed.
Lemma gr_lookup_new : (s_regions st') !! rid = Some r'.
Proof. rewrite gr_regions, lookup_insert_eq. reflexivity. Qed.
Lemma gr_conc q : conc st' q = conc st q.
Proof.
  unfold conc, get_region. destruct (decide (fst q = rid)) as [E|NE].
  - rewrite E, gr_lookup_new, Hr. reflexivity.
  - rewrite gr_lookup_old by exact NE. reflexivity.
Qed.
Lemma gr_ru : round_up_pg (off + 4096) = round_up_pg off + 4096.
Proof. rewrite !round_up_pg_aligned; [lia| exact OAL|]. Z.div_mod_to_equations. lia. Qed.

Lemma ptrs_in_grow P : ptrs_in P st -> ptrs_in P st'.
Proof. intros H. exact H. Qed.
End GROW.

End CANSEC1.
End F_am_K2.

Module F_alloc_meta.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM14.
Import MM12. Import MM12.F_mm_syscalls. Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_B. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_Bpres.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
Import MM15. Import MM15.ProgDeps.
Import MM13. Import MM13.MallocKit_B. Import MM12. Import MM12.MallocModel_B. Import MM07. Import MM07.MallocKit_B2. Import MM14. Import MM14.MallocKit_B3. Import MM07.F_ntf_B.
Import MM07. Import MM07.F_am_A. Import MM07.F_am_K. Import F_am_K2. Import MM10. Import MM10.F_am_C. Import MM09. Import MM09.F_am_D. Import MM10.F_am_E. Import MM10.F_am_F. Import MM09.F_am_G. Import MM01. Import MM01.F_am_H. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_am_P.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

Module A2 := MallocKit_A2.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Definition magree (C : Z -> Prop) (m m' : mem) : Prop := forall a, 0 <= a < 2^64 -> ~ C a -> m' (wa a) = m (wa a).

Lemma magree_refl C m : magree C m m. Proof. intros a _ _; reflexivity. Qed.
Lemma magree_trans (C1 C2 C3 : Z -> Prop) m1 m2 m3 :
  magree C1 m1 m2 -> magree C2 m2 m3 -> (forall a, C1 a -> C3 a) -> (forall a, C2 a -> C3 a) -> magree C3 m1 m3.
Proof. intros A B I1 I2 a Ha Hc. rewrite (B a Ha) by (intros X; apply Hc, I2, X). apply A; [exact Ha|]. intros X; apply Hc, I1, X. Qed.
Lemma magree_of_munch C W m m' : munch W m m' -> ivs_covered C W -> magree C m m'.
Proof.
  intros MU COV a Ha Hc. apply MU. rewrite wa_unsigned by lia.
  revert COV Hc. clear. induction W as [|[lo hi] W IH]; cbn; intros COV Hc; [exact I|].
  destruct COV as [C1 COV]. split; [| apply IH; assumption]. intros Hin. apply Hc. apply C1. exact Hin.
Qed.

(* [comment removed for export] *)
Section ASM.
Variables (R : Type) (k : mstate -> optr -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : mstate) (lo : Z) (errv : word).
Hypothesis AMP : AMpre st.
Hypothesis TK : ticks_ok st.
Hypothesis BL : brk_link_ps st s.
Hypothesis LO : ATOP <= lo.
Hypothesis LOLE : lo <= bv_unsigned sp - AM_STACK.
Hypothesis GP : gp = Z_to_bv 64 0x1a848.
Hypothesis TP : tp = Z_to_bv 64 0x1a668.

Definition FP (stX : mstate) (a : Z) : Prop := alloc_fp (fun k => k <> RKGroup) stX lo (bv_unsigned sp) a \/ fresh_addr st a.

Lemma FP_am stX a : am_fp stX lo (bv_unsigned sp) a -> FP stX a.
Proof. intros H. left. apply am_fp_alloc_fp. exact H. Qed.

Lemma ETP : errno_addr tp = 0x1a668 - 164.
Proof. rewrite TP, unsigned_lit by lia. reflexivity. Qed.

(* [comment removed for export] *)
Lemma FP_mono stX stY a :
  (forall rid r, (s_regions stX) !! rid = Some r -> exists r', (s_regions stY) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  FP stX a -> FP stY a.
Proof.
  intros HR [[X|[X|[X|(rid & r & Hr & K & X)]]]|X]; [left; left; exact X| left; right; left; exact X| left; right; right; left; exact X| | right; exact X].
  destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L'). left. right. right. right. exists rid, r'. split; [exact Hr'|]. split; [rewrite K'; exact K|].
  assert (RU : round_up_pg (r_len r) <= round_up_pg (r_len r')).
  { unfold round_up_pg, PGSZ. change (4096 - 1) with (Z.ones 12). rewrite !Z.land_ones by lia. Z.div_mod_to_equations. lia. }
  unfold lr_lo in *. rewrite K', B'. lia.
Qed.

Lemma FP_same stX stY a : s_regions stY = s_regions stX -> FP stX a -> FP stY a.
Proof. intros E. apply FP_mono. intros rid r Hr. exists r. rewrite E. repeat split; auto; lia. Qed.

Lemma FP_below stX a : regions_wf stX -> FP stX a -> a < bv_unsigned sp /\ ~ (AUXV_CELL <= a < AUXV_CELL + 8).
Proof.
  intros (_ & WR & _) [[X|[X|[X|(rid & r & Hr & K & X)]]]|X]; rewrite ?TP in X; unfold AUXV_CELL, LIBC, CTX, AM_STACK in *;
    rewrite ?unsigned_lit in X by lia; [lia| lia| lia| |].
  - destruct (WR _ _ Hr) as (_ & _ & _ & RBC & RF). destruct (reserved_disjoint _ _ RF) as [D1 D2]. pose proof (lr_lo_ge r). atop_facts. lia.
  - pose proof (fresh_image st a X (amp_reserved st AMP)). destruct X as [C _]. atop_facts. lia.
Qed.

Lemma errno_not_amfp stX a : regions_wf stX -> am_fp stX lo (bv_unsigned sp) a -> ~ (errno_addr tp <= a < errno_addr tp + 4).
Proof. intros WF X. rewrite TP. eapply am_fp_not_errno; [exact X| exact WF| exact LO]. Qed.

(* [comment removed for export] *)
Lemma brk_am_took X q c : c_brk (ctx (am_took X q c)) = c_brk (ctx X). Proof. reflexivity. Qed.
(* [comment removed for export] *)
Lemma am_take_took {RR} (Xst : mstate) (pp : aptr) (kk : mstate -> optr -> Malloc.M RR) (bl : Malloc.M RR) :
  am_take (upd_ctx (fun c => set_avail_meta (Some (aadd pp AREA_HDR)) (set_avail_meta_count NSLOTS c)) Xst) kk bl
  = kk (am_took Xst (aadd pp AREA_HDR) 100) (Some (aadd pp AREA_HDR)).
Proof. reflexivity. Qed.
Lemma conc_am_took X q c y : conc (am_took X q c) y = conc X y. Proof. reflexivity. Qed.
Lemma brk_carve stY p : c_brk (ctx (carve_st stY p)) = c_brk (ctx stY).
Proof.
  unfold carve_st. cbn [ctx upd_ctx s_ctx set_avail_meta_areas set_avail_meta_area_count c_meta_area_tail].
  destruct (c_meta_area_tail (s_ctx stY)); reflexivity.
Qed.
Lemma conc_carve stY p y : conc (carve_st stY p) y = conc stY y.
Proof. unfold conc, get_region. rewrite carve_st_regions. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma repfoot_low stY a : regions_wf stY -> repfoot stY a -> a < ATOP /\ ~ (errno_addr tp <= a < errno_addr tp + 4).
Proof.
  intros WF H. rewrite ETP. pose proof WF as (_ & WR & _ & WA & WG). atop_facts.
  destruct H as [C|[C|[C|[C|[C|[C|C]]]]]]; unfold CTX, MLOCK, NEED_LOCKS, MallocRep.PAGE_SIZE_A in *; try lia.
  - destruct C as (ak & ar & Hak & Hin). destruct (area_conc stY ak ar WF Hak) as (rra & Hra & Ca & Sa0 & Sa1 & SaL & NKa & RB0 & RBAL & RBC).
    destruct (WR _ _ Hra) as (_ & _ & _ & _ & RF). destruct (reserved_disjoint _ _ RF) as [D1 D2]. atop_facts. lia.
  - destruct C as (b & gh & Hb & Hin). destruct (group_conc stY b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & Al & RB0 & RBC).
    destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RF). destruct (reserved_disjoint _ _ RF) as [D1 D2]. atop_facts. lia.
  - destruct C as (rid & rg & v & Hrg & Krg & Hin & _). destruct (WR _ _ Hrg) as (_ & _ & _ & RBC & RF). destruct (reserved_disjoint _ _ RF) as [D1 D2]. atop_facts. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma live_ranges_same stA stB : s_regions stB = s_regions stA -> s_reserved stB = s_reserved stA -> live_ranges stB = live_ranges stA.
Proof. intros E1 E2. unfold live_ranges. rewrite E1, E2. reflexivity. Qed.

Lemma fresh_of_ranges_free stY x L a :
  s_regions stY = s_regions st -> s_reserved stY = s_reserved st ->
  ranges_free (live_ranges stY) x L = true -> x + L <= ATOP -> x <= a < x + L -> fresh_addr st a.
Proof.
  intros E1 E2 RF XC Ha. split; [lia|]. rewrite (live_ranges_same st stY E1 E2) in RF.
  eapply ranges_free_sub; [exact RF| lia| lia| lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma image_range_clear stY x L : s_reserved stY = agent_reserved -> ranges_free (live_ranges stY) x L = true -> 0 < L ->
  x + L <= 0x10000 \/ 0x1b000 <= x.
Proof.
  intros RS RF HL. unfold live_ranges in RF. rewrite RS in RF.
  pose proof (ranges_free_In _ _ _ _ _ RF ltac:(apply in_or_app; left; left; reflexivity)).
  pose proof (ranges_free_In _ _ _ _ _ RF ltac:(apply in_or_app; left; right; left; reflexivity)). cbn in *. lia.
Qed.
End ASM.

End CANSEC1.
End F_alloc_meta.

Module F_free_spec.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool. From Stdlib Require Import Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. Import MM13. Import MM13.MallocBlocks. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_B. Import MM12.MallocFacts_B_reach. Import MM12.Malloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
Import MM15. Import MM15.ProgDeps.
Import MM13. Import MM13.MallocKit_B. Import MM07. Import MM07.MallocKit_B2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_Bpres. Import MM04. Import MM04.F_ntf. Import MM09. Import MM09.F_free_K. Import MM01. Import MM01.F_free.
Import MM09.
Import MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma lb_remove_lbrm LB (p : bptr) A n : List.NoDup (map blk_slot LB) -> In (p, A, n) LB ->
  lb_remove p LB = lbrm LB (p, A, n).
Proof.
  intros ND Hin. unfold lb_remove, lbrm. apply filter_ext_in. intros x Hx.
  unfold bptr_eqb, blk_id, blk_slot. cbn [fst snd].
  destruct (aptr_eqb_spec' (fst (fst (fst x))) (fst p)) as [E|NE]; cbn [andb negb].
  - pose proof (NoDup_map_inj_in blk_slot LB ND x (p, A, n) Hx Hin E) as ->. cbn. rewrite Z.eqb_refl. cbn. tauto.
  - tauto.
Qed.

Lemma NoDup_map_perm {A B} (f : A -> B) (l l' : list A) : Permutation l l' -> List.NoDup (map f l) -> List.NoDup (map f l').
Proof. intros P ND. eapply Permutation_NoDup; [apply Permutation_map; exact P| exact ND]. Qed.

Lemma lbrm_perm LB LB' blk : Permutation LB LB' -> Permutation (lbrm LB blk) (lbrm LB' blk).
Proof. intros P. unfold lbrm. apply filter_Permutation. exact P. Qed.

Lemma In_lbrm_perm LB LB' blk b : Permutation LB LB' -> In b (lbrm LB blk) -> In b (lbrm LB' blk).
Proof. intros P H. eapply Permutation_in; [apply lbrm_perm; exact P| exact H]. Qed.

(* [comment removed for export] *)
Section FP.
Variables (st st' : mstate) (LB0 : list block) (blk : block) (lo sp : Z) (m m' : mem).
Hypothesis C : CINV st LB0.
Hypothesis LO : ATOP <= lo.
Hypothesis LS : lo <= sp.
Hypothesis BLKR : forall blk', In blk' (lbrm LB0 blk) -> exists r', (s_regions st') !! fst (blk_slot blk') = Some r'.
Hypothesis SHR : forall rid r', (s_regions st') !! rid = Some r' -> (s_regions st) !! rid = Some r'.

Let FPT := fun a => free_fp st lo sp a \/ DROPPED st st' a \/ 107972 <= a < 107976.
End FP.

End CANSEC1.
End F_free_spec.

Module Malloc_ifaceP.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool. From Stdlib Require Import Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM15. Import MM15.MallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. Import MM12. Import MM12.Malloc_iface. Import MM11. Import MM11.MallocKit_AB. Import MM15.InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. Import MM01. Import MM01.F_malloc_top. Import MM07. Import MM07.F_malloc_big.
Import MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma rw_cells_app : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <->
  rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply HW2. lia.
Qed.

End CANSEC1.
End Malloc_ifaceP.
