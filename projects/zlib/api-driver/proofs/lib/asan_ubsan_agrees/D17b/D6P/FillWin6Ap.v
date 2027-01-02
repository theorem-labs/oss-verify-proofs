(*                   (zlib 1.4): the P twin of flush's 1.4               (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6Ap () := KReplay.lz_vm "#$_$C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2E16MemRel5cellsC:!soZ4D17b2DP5DPImg5psegs!wL>Z!vZ/!uj23nat!sEC1!vP25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!ta@1!s`>t!sB<3pow!wFf6mapped!t5=mul!uk82eq00C8!tOZ8PropExec4getrK!ziD1K!tR74True01C!se@4BvWf!vH_:SymEx2Expr2zw!vH=add!xV@3!{L\8ZlibSpec6zmodel<DeflateState9ds_w_size!u[`FillWinMem5fp_sp!ssj4fp_S!sr_8DSLayout8dsl_SIZE!thnW!thip_wind!}Fa!wG2PV!tih6p_prev!tgnHD!tgkhead!{yy<ds_hash!{|o7fp_strm!utk!srdZ!z<'z!{~q5fp_IN!tih5zp_in!xRl6ZIface7arr_len!yRy8cs_input!t,y7ds!xi%!t+l!x$'!v@$wf_wsr!xxnwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{?o!u34a!u3z;cs_avail!u4|8wf_inlen!#A^<sub!sC<>pow_pos_nonnegI!#C|<!#H><:pow!sf&!#ID;4list01I4!sj&9micromega:ZM!s1';!t#%!v:$!#MC=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#PN<!v>%1K!#SyB2!t3E4!t}I5!x9<8B!v;&!sH6!{f-CZ!sT$Checker_soundK!#Or:1!y0=bool00K!sFA1!tZA=!tZ0C!{x<4findC!ts78eq_ind_r!#3?;6modulo!sF<9mod_small!#@awget!s~s8arr_ini!t#t<!u#&!t'q;LmatchModel2pb!#@U^!#X,%<cell_read_at!|hE!~@F5!}3I!#3|E7!ze86!ze%!urf4cell!{S=of_nat!#Zz9x!#Zzf3rdn!#5FC1!#e7:?!s<26BvBase=bytes_le_to_ZI!ts[6CatSim6msteps!#]`gmks!{q]4D17b3D6P6Segs6p7s6p_rom!#A}<eqb!u'\7CatExec6w!vl$!wISZ_to_le_!sc%<!uic!#K9&6Ap3FXG4Walk3sh!#W\_9!#`C$Tac6reg_in!#D9A2!#:=A2!wO<4lan!#dn=lt!#4v_!#b[,6szwrap!}h9or!#G8=8eqb_spec!#=:;7reflect!#==-5Lists7ListDef6Forall02I!#4H^!uD%8sidecond!#mYa!st'c_denot!yFi3mkEC!vF;3app!zUjNoVals!#TYi3fam!#PAx9ds!#cde!v}-F0'K!yYo5K!|mi4e!#>@$!sto2!stp9!stp>!wLp1K!#{n?5Instr;branch_!sX$!v:q;!stp!#w9<7add_0_r!#7zi2!#vy==mod_pos_b!#N7$!#M5>!#WQ/3!#EyC5Psatz!#Pz7!s{;2!s{K6!s{N1!s{K4!#Gu=3Pol!spM5!sOK7!#;PB1!#:Ze9scs!#:[n=!tj%_of_rev!#T[73and!u2a!t=,7pins_ok!#UR<prod00I!}So!#VH=!t<$!#\RF3!}vkv!#E|i8vb_goals!vi<3nat00!#Srw8wb_range!#Txxwb!u+yp!u+'!x:i3vf!{}j8f!x;&!|tjrg!su$!#HHe6region00K!srm!#5^f7flat_ok!#HG<s!#Xba!u&&sok!t5@fst!#RlJ>Riscv!sE+8store_ok!#Yi<to_na!#88i>symex_!tC+!#5J4;ZifyClasses;rew_iff_rev!#PO2Peano2le!#lj7!sk/5mkre!#\@34Znat5Nat2Z6inj_le!$6N@;bv_unsigned!t?B7!u+&!sMB9and_morph!sOB6eq!su%!#;]58!v<%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!w8E!#Q#k8!#3L%!#4Ci;!z>&ound!#[IyfwC!tzi4RVal!#5He9sym_state01!#K6o6!stp=!stp<!stp4!#:cfsentry!#:ch!sr&1I!y5p!#]nf3run!}bj!uZ$!ti%!#;A;6length!$Np=N00!#8%@5bv_eq!#>Mfregs_ok!#>0g_reg!#Bhjchanged!stjsr_pins!u\f5sr_i!#AWginv!w?i4s_pc!snf9mem!#S%d!vF+_log!$$S9x01!#~x;tra!woh6s!#~#$3!|V%7tactics<f_equal_hel!#>-i:!#o^$_sub!uL83not!#S0E7!#n-75False00!#>8x<slide_val_eq".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Notation zstR := (zst DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(*         (E14, ruling (a')): fill_window's frame below its sp is 192 bytes (was 144): its own 112 and, below it,
   crc32_z's 80 at wrap 2 (adler32_z's 32 at wrap 1). deflate_slow maps 208 there (DeflSlow6_1p.GD). *)
Definition FR : Z := 192.

(* [comment removed for export] *)
Lemma shl32_shr31 : forall n, 1 <= n < 2 ^ 31 ->
  (n * 2 ^ 32 + -4294967296) mod 2 ^ 64 / 2 ^ 31 = 2 * n - 2.
Proof using .
  intros n Hn. rewrite Z.mod_small by lia.
  replace (n * 2 ^ 32 + -4294967296) with ((2 * n - 2) * 2 ^ 31) by lia.
  apply Z.div_mul. lia.
Qed.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.   (* [comment removed for export] *)
Variable ROM : (word -> option byte) -> Prop.   (* [comment removed for export] *)
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc 192 mem S sp p zp ds.
Hypothesis Hwrap1 : ds_wrap ds = 1.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6p ROM.
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis MEMSET : memset_run6p.
Hypothesis ADLER : adler32_run6p ROM.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).

(* [comment removed for export] *)
Definition LF : franges :=
    [(sp - 192, 192); (S + 128, 4); (S + 152, 8); (S + 172, 12); (S + 5932, 4); (S + 5952, 12);
   (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, 24); (strm + 96, 8)].
(* 1.4 (unit-d, shared step 5): (S + 5952, 12) = high_water (8 bytes at 5952) and slid (4 bytes at 5960, set to 1
   by the inlined slide_hash's `sw s10,28(s4)` at        ); 1.3.1 had high_water at (S + 5944, 8) *)

(* [comment removed for export] *)
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6P_LO <= x < IMG6P_HI -> False.

(* [comment removed for export] *)
Definition fr_layout : list (Z * nat) :=
  [(8, 8%nat); (16, 8%nat); (24, 8%nat); (32, 8%nat); (40, 8%nat); (48, 8%nat);
   (56, 8%nat); (64, 8%nat); (72, 8%nat); (80, 8%nat); (88, 8%nat); (96, 8%nat); (104, 8%nat)].
Definition fr_vals : list Z :=
  [bv_unsigned (getr regs0 27); bv_unsigned (getr regs0 26); bv_unsigned (getr regs0 25);
   bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 22);
   bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 19);
   bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 8); bv_unsigned ra].
Definition FRM (m : word -> option byte) : Prop := fields DPImg.psegs m (sp - 112) fr_layout fr_vals.

(* [comment removed for export] *)
Definition CSTL (s : deflate_state) : Prop :=
  arr_len (ds_window s) = 2 * ws /\ arr_len (ds_prev s) = ws /\ arr_len (ds_head s) = hs
  /\ cs_input (ds_strm s) = cs_input (ds_strm ds) /\ ds_wrap s = ds_wrap ds
  /\ ds_w_size s = ws /\ ds_hash_size s = hs.

(* [comment removed for export] *)
Definition RI (m : word -> option byte) (s : deflate_state) : Prop :=
  zstR m S p zp s /\ FRM m
  /\ mapped m (sp - 192) 192 /\ mapped m S dsl_SIZE /\ mapped m W (2 * ws)
  /\ mapped m PV (2 * ws) /\ mapped m HD (2 * hs) /\ mapped m strm zsl_SIZE
  /\ agree_out LF mem m /\ (forall x, mem x <> None -> m x <> None) /\ ROM m.

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fr_layout_within : layout_within fr_layout 112 = true.
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Lemma RI_transport : forall m m' s s' (G : franges),
  RI m s -> CSTL s ->
  agree_out G m m' -> (forall x, in_franges G x -> in_franges LF x) ->
  (forall x, m x <> None -> m' x <> None) ->
  (disj_franges G S dsl_SIZE -> ds_window s' = ds_window s /\ ds_prev s' = ds_prev s /\ ds_head s' = ds_head s ->
     dsl_scalars DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc m S p s' -> True) ->
  dsl_scalars DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc m' S p s' ->
  dsl_windowA DPImg.psegs m' p s' -> dsl_prevA DPImg.psegs m' p s' -> dsl_headA DPImg.psegs m' p s' ->
  zsl_scalars DPImg.psegs m' strm zp S (ds_strm s') -> zsl_input DPImg.psegs m' zp (ds_strm s') ->
  disj_franges G (sp - 112) 112 ->
  RI m' s'.
Proof using HFW HLFimg ROM_local.
  intros m m' s s' G (Hz & Hfr & M1 & M2 & M3 & M4 & M5 & M6 & Hag & Hgr & Hrom) HC HagG HGLF Hgr' _
         Hsc' Hw' Hp' Hh' Hzs' Hin' HdF. open_fw.
  unfold RI. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
  - unfold zst. split; [exact Hsc'|]. split; [exact Hw'|]. split; [exact Hp'|]. split; [exact Hh'|]. split; [exact Hzs'|exact Hin'].
  - unfold FRM in *. eapply (fields_agree_out DPImg.psegs G); [exact Hfr | exact fr_layout_within | exact HagG | exact HdF | lia | lia].
  - intros x Hx. apply Hgr'. exact (M1 x Hx).
  - intros x Hx. apply Hgr'. exact (M2 x Hx).
  - intros x Hx. apply Hgr'. exact (M3 x Hx).
  - intros x Hx. apply Hgr'. exact (M4 x Hx).
  - intros x Hx. apply Hgr'. exact (M5 x Hx).
  - intros x Hx. apply Hgr'. exact (M6 x Hx).
  - intros x Hx. rewrite (HagG x) by (intros HG; exact (Hx (HGLF _ HG))). exact (Hag x Hx).
  - intros x Hx. apply Hgr'. exact (Hgr x Hx).
  - apply (proj1 ROM_local m m' Hrom). intros x Hx. apply HagG. intros HG. exact (HLFimg _ (HGLF _ HG) Hx).
Qed.

(* [comment removed for export] *)
Lemma zst_keep_S : forall m m' s G, RI m s -> agree_out G m m' -> disj_franges G S dsl_SIZE ->
  dsl_scalars DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc m' S p s.
Proof using HFW.
  intros m m' s G (Hz & _) Hag Hd. open_fw.
  eapply (dsl_scalars_agree DPImg.psegs _ _ _ G); [exact (proj1 Hz) | exact Hag | exact Hd | lia | unfold dsl_SIZE; lia].
Qed.

Lemma zst_keep_W : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G W (2 * ws) ->
  dsl_windowA DPImg.psegs m' p s.
Proof using HFW.
  intros m m' s G (Hz & _) (Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & Hw & _). unfold dsl_windowA in *. rewrite Hl in Hw |- *.
  eapply (cells_agree_out DPImg.psegs G); [exact Hag | | cbn; lia | lia | lia | exact Hw].
  replace (1 * (2 * ws)) with (2 * ws) by lia. exact Hd.
Qed.

Lemma zst_keep_PV : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G PV (2 * ws) ->
  dsl_prevA DPImg.psegs m' p s.
Proof using HFW PV2.
  intros m m' s G (Hz & _) (_ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & Hpv & _). unfold dsl_prevA in *. rewrite Hl in Hpv |- *.
  eapply (cells_agree_out DPImg.psegs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hpv].
Qed.

Lemma zst_keep_HD : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G HD (2 * hs) ->
  dsl_headA DPImg.psegs m' p s.
Proof using HD2 HFW.
  intros m m' s G (Hz & _) (_ & _ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & _ & Hh & _). unfold dsl_headA in *. rewrite Hl in Hh |- *.
  eapply (cells_agree_out DPImg.psegs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hh].
Qed.

Lemma zst_keep_Z : forall m m' s G, RI m s -> agree_out G m m' -> disj_franges G strm zsl_SIZE ->
  zsl_scalars DPImg.psegs m' strm zp S (ds_strm s).
Proof using HFW.
  intros m m' s G (Hz & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & Hzs & _).
  eapply (zsl_scalars_agree DPImg.psegs G); [exact Hzs | exact Hag | exact Hd | lia | unfold zsl_SIZE; lia].
Qed.

Lemma zst_keep_IN : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G INP ILEN ->
  zsl_input DPImg.psegs m' zp (ds_strm s).
Proof using HFW.
  intros m m' s G (Hz & _) (_ & _ & _ & Hinp & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & _ & Hin).
  unfold zsl_input in *. rewrite Hinp in Hin |- *.
  eapply (cells_agree_out DPImg.psegs G); [exact Hag | | cbn; lia | lia | lia | exact Hin].
  replace (1 * ILEN) with ILEN by lia. exact Hd.
Qed.

(* [comment removed for export] *)
Lemma RI_updS : forall m s (off : Z) (w : nat) v s',
  RI m s -> CSTL s ->
  dsl_scalars DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
  ds_window s' = ds_window s -> ds_prev s' = ds_prev s -> ds_head s' = ds_head s -> ds_strm s' = ds_strm s ->
  sub_franges LF (S + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= dsl_SIZE ->
  RI (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) s'.
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros m s off w v s' HRI HC Hsc' Ew Ep Eh Est Hsub Ho1 Ho2. open_fw.
  assert (Hag : agree_out [(S + off, Z.of_nat w)] m (wbytes m (zw (S + off)) (Z_to_le_bytes w v))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; lia. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw (S + off)) (Z_to_le_bytes w v) x <> None).
  { intros x Hx. apply wbytes_grows. exact Hx. }
  apart 0%nat 1%nat. apart 1%nat 2%nat. apart 1%nat 3%nat. apart 1%nat 4%nat. apart 1%nat 5%nat. apart 1%nat 6%nat.
  eapply (RI_transport m _ s s' [(S + off, Z.of_nat w)] HRI HC Hag); try assumption.
  - intros x Hx. apply Hsub. cbn in Hx. lia.
  - intros; exact I.
  - unfold dsl_windowA. rewrite Ew. apply (zst_keep_W m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. rewrite Ep. apply (zst_keep_PV m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. rewrite Eh. apply (zst_keep_HD m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - rewrite Est. apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - rewrite Est. apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
Lemma RI_updZ : forall m s (off : Z) (w : nat) v st',
  RI m s -> CSTL s ->
  zsl_scalars DPImg.psegs (wbytes m (zw (strm + off)) (Z_to_le_bytes w v)) strm zp S st' ->
  cs_input st' = cs_input (ds_strm s) ->
  sub_franges LF (strm + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= zsl_SIZE ->
  RI (wbytes m (zw (strm + off)) (Z_to_le_bytes w v)) (set_strm s st').
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros m s off w v st' HRI HC Hzs' Ein Hsub Ho1 Ho2. open_fw.
  assert (Hag : agree_out [(strm + off, Z.of_nat w)] m (wbytes m (zw (strm + off)) (Z_to_le_bytes w v))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; lia. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw (strm + off)) (Z_to_le_bytes w v) x <> None).
  { intros x Hx. apply wbytes_grows. exact Hx. }
  apart 0%nat 5%nat. apart 1%nat 5%nat. apart 2%nat 5%nat. apart 3%nat 5%nat. apart 4%nat 5%nat. apart 5%nat 6%nat.
  eapply (RI_transport m _ s (set_strm s st') [(strm + off, Z.of_nat w)] HRI HC Hag); try assumption.
  - intros x Hx. apply Hsub. cbn in Hx. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold zsl_input. cbn [ds_strm set_strm]. rewrite Ein.
    pose proof (zst_keep_IN m _ s _ HRI HC Hag) as K. unfold zsl_input in K. apply K.
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
Lemma RI_updW : forall m m' s w' lo hi,
  RI m s -> CSTL s ->
  agree_out [(W + lo, hi - lo)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  0 <= lo -> lo <= hi -> hi <= 2 * ws ->
  arr_len w' = 2 * ws -> cells DPImg.psegs m' W 1 1 (2 * ws) (arr_get w') ->
  RI m' (set_window s w').
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros m m' s w' lo hi HRI HC Hag Hgr Hlo Hlh Hhi Hlen Hc. open_fw.
  apart 0%nat 2%nat. apart 1%nat 2%nat. apart 2%nat 3%nat. apart 2%nat 4%nat. apart 2%nat 5%nat. apart 2%nat 6%nat.
  eapply (RI_transport m m' s (set_window s w') [(W + lo, hi - lo)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF. cbn [in_franges]. do 6 right. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - unfold dsl_windowA. cbn [ds_window set_window]. rewrite Hlen. exact Hc.
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
Lemma RI_updHD : forall m m' s h',
  RI m s -> CSTL s ->
  agree_out [(HD, 2 * hs)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len h' = hs -> cells DPImg.psegs m' HD 2 2 hs (arr_get h') ->
  RI m' (set_head s h').
Proof using HFW HLFimg PV2 ROM_local.
  intros m m' s h' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 0%nat 4%nat. apart 1%nat 4%nat. apart 2%nat 4%nat. apart 3%nat 4%nat. apart 4%nat 5%nat. apart 4%nat 6%nat.
  eapply (RI_transport m m' s (set_head s h') [(HD, 2 * hs)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF. cbn [in_franges]. do 8 right. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. cbn [ds_head set_head]. rewrite Hlen. exact Hc.
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
Lemma RI_updPV : forall m m' s pv',
  RI m s -> CSTL s ->
  agree_out [(PV, 2 * ws)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len pv' = ws -> cells DPImg.psegs m' PV 2 2 ws (arr_get pv') ->
  RI m' (set_prev s pv').
Proof using HD2 HFW HLFimg ROM_local.
  intros m m' s pv' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 0%nat 3%nat. apart 1%nat 3%nat. apart 2%nat 3%nat. apart 3%nat 4%nat. apart 3%nat 5%nat. apart 3%nat 6%nat.
  eapply (RI_transport m m' s (set_prev s pv') [(PV, 2 * ws)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF. cbn [in_franges]. do 7 right. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. cbn [ds_prev set_prev]. rewrite Hlen. exact Hc.
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fwC : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [EVar 1%nat]
      [(addr! (AddrP.f_fill_window + 0x64)); (addr! (AddrP.f_fill_window + 0xa0)); (addr! (AddrP.f_fill_window + 0x100)); (addr! (AddrP.f_fill_window + 0x120)); (addr! (AddrP.f_fill_window + 0x148)); (addr! (AddrP.f_fill_window + 0x168)); (addr! (AddrP.f_fill_window + 0x170)); (addr! (AddrP.f_fill_window + 0x17c)); (addr! (AddrP.f_fill_window + 0x1c4)); (addr! (AddrP.f_fill_window + 0x1e4));
       (addr! (AddrP.f_fill_window + 0x218)); (addr! (AddrP.f_fill_window + 0x278)); (addr! (AddrP.f_fill_window + 0x2e4)); (addr! (AddrP.f_fill_window + 0x2f4)); (addr! (AddrP.f_fill_window + 0x378)); AddrP.f_memcpy; AddrP.f_adler32; AddrP.f_crc32; AddrP.f_memset] [].
(* 1.4: the loop exit / high_water block starts at         (`ld a0,20(s4)`);         is inside the insert loop *)

(* [comment removed for export] *)
Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(* [comment removed for export] *)
Definition shv (m : Z) : Z := if m <? ws then 0 else m - ws.

Lemma slide_val_eq : forall mv, 0 <= mv < 65536 -> 512 <= ws <= 32768 ->
  Z.land ((if mv <? (szwrap 32 (mv - ws)) mod 2 ^ 64 then 1 else 0) + -1) (szwrap 32 (mv - ws)) = shv mv.
Proof using .
  intros mv Hm Hws. unfold shv. rewrite (szwrap32_small (mv - ws)) by lia.
  destruct (Z.ltb_spec mv ws) as [C|C].
  - rewrite zmod64_neg by lia. destruct (Z.ltb_spec mv (mv - ws + 2 ^ 64)); [|lia]. apply Z.land_0_l.
  - rewrite (Z.mod_small (mv - ws)) by lia. destruct (Z.ltb_spec mv (mv - ws)); [lia|]. apply Z.land_m1_l.
Qed.

Lemma shv_shm : forall mv, 0 <= mv < 65536 -> shv mv = shm ws mv.
Proof using HFW.
  intros mv Hm. open_fw. unfold shv. rewrite shm_small by lia.
  destruct (Z.ltb_spec mv ws), (Z.leb_spec ws mv); lia.
Qed.

Lemma shv_range : forall mv, 0 <= mv < 65536 -> 0 <= shv mv < 65536.
Proof using HFW. intros mv Hm. open_fw. unfold shv. destruct (Z.ltb_spec mv ws); lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section SlideLoop.
Variables (PC PCX : word) (B : Z).
Hypothesis HB : 2 <= B /\ B < 2 ^ 63.
Hypothesis HPC : (PC = ((waddr! (AddrP.f_fill_window + 0x100)) : word) /\ PCX = ((waddr! (AddrP.f_fill_window + 0x120)) : word)) \/ (PC = ((waddr! (AddrP.f_fill_window + 0x148)) : word) /\ PCX = ((waddr! (AddrP.f_fill_window + 0x168)) : word)).

Local Ltac hl_run pc dirs k a F :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A12 := fresh "A12" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6p_rom] =>
  symex DPImg.psegs fwC 12%nat dirs [RVal (EApp1 F (EVar 33))]
    [(12, EAdd (EVar 32) (EShl (EVar 33) 1)); (13, EAdd (EVar 32) (ELit (-2))); (10, EVar 34)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 16)] NoRegions
    [B; k - 1; ws] NoVals (fam (ds_window ds) a a (cs_input (ds_strm ds))) F0'
    (mkst regs pc m s6p_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split;
      [ exact Hms
      | split; [ symex_reg HR (12%bv : reg) as A12; rewrite A12; change (2 ^ 1) with 2; f_equal; lia | fr_weak Hfr ] ] ]
  end.

Lemma hl_step : forall regs m (g : Z -> Z) k n,
  cells DPImg.psegs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) -> n < 2 ^ 31 ->
  mapped m B (2 * n) ->
  getr regs 12 = zw (B + 2 * k + -2) -> getr regs 13 = zw (B + -2) -> getr regs 10 = zw ws ->
  1 <= k <= n ->
  exists R, msteps DPImg.psegs (mkst regs PC m s6p_rom)
              (mkst R (if k - 1 =? 0 then PCX else PC)
                    (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1))))) s6p_rom)
    /\ getr R 12 = zw (B + 2 * (k - 1) + -2)
    /\ (forall r : reg, reg_in r [12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HB HFW HPC.
  ltac2:(KReplay.run1z (kr_t_FillWin6Ap ()) [] "#+_pp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR$O1S17O1S18O1S19O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&7!s_%?O1pB1!td%3nS1@Q1@!s7%Q!s2$g004Lg005US1Af3p,1Bg006bS1B!tP,S1Cg007@S1DQ1Dg007_S1E!s@%Ff0f2O7!sq%8>S1Gg008YS1Hg0095S1If0O2S1Jg009SS1K!sV$2O2Q1GQ1HQ1If5f1O1O2Q1K!s1%Q!tJ&!s%>:!tK%LO1S1M!vC%!vI'NO1S1OO1S1PO2O2!uc%i201ipB1120Q1Kf2g009oS1QQ1C!t<$1!s%-!ui&RO1S1SO1S1TO1S1UO2S1VO2g00:Lf6!vG&;VS1WQ1Cf3O2O3g00<3S1X!wU%<MS1Yf8g00=TS1ZQ15!uO-!t6,[O1S1\O1S1]g00>7S1^g00>SS1_!sY$]O2dO3S1`!tJ$?6S1ag00@@S1bQ1bp,1BQ!tQ%5O2S1c!sL$@]S1d!x-/eO2O1O3Q!tj$Q1Yf9Q!t`,1Q1[!sM%fQ1^Q!tF&f!tF$O2Q1a!t6+eO2S1gO1S1h!ss/:Q!uU04!ss%i!ss-i!ss,g00A;S1jp,2ds!sP%kO3!x|'B!u%$f8O2Q1Hf8f7O2!uH$B[Q1A!y/11!s+1!s%22Q!vs%l!y41m!s5/!s9%n!s}7!s/%mO1S1o!sW3p!tV:!sO4q!sO1!tY+S1rp,3memp,1Sp,2spp,1pp,2zp!v4$p,3HFWO<!v3'r!sJ$!v1$!s0$Q!zw0!z]$sO1S1tO2S1u!vP&Ch!vP$nQ1pQ1qQ!tARIp,1S!t@$!xk%Sg00E4O2Q!t-+FB!t-\KQ1Ig00GNS1vp,1p!~\%HQ1bQ!s7'!{:%Q!y=,2S1w!tM/H\!uU`g00IiS1x!tM3!s7&Q!t;1K5!t;cLBS1y!t;3y!ub/g00MNS1z!ug+!tO/O1!tOcP@S1{!tO3!s7&g00QL!t=/RZ!t=cSgS1|!sI$!#8%%!t>$!s8'g00U2!#9%$VJg00WiS1}!~o-~O2S20!t`/YG!xz,Q!vC+!s,$g00Zd!t~WS21O4!#4#,MO1S22!z2023!sC$!tH,BQ1NO1S24O2S25!ti$\1!ti<Q!t023!sH/!wM&!s5'Q!#:N$g00]N!swC!w'&^jQ!vU/26!se$`K!t^IIg00ag!sh17!wr%27!#3i,9O1S28O2S29!to&cI!toFbQ26Q!sw$20O2fBg00dhS2:fE!v%'O2S2;g00eES2<!t<$tO2S2=!#3#$Q1CO2S2>!tz%!sB$!s?'u!#=m&!s+%S2?!sK'!sY$@g00emS2Ag00fIS2B!t&%f1O3pB0000i212HapB0121S2CQ2@Q2A!si'!t'/!sF$DQ1^i226__sat3pB2122i23!s6%4!s6$3S2E!si$!#B1%fmS2Fg00gMS2G!{U$h9S2HQ!s3'YS2I!sP%i7S2JQ1@f2O2S2Kf1g00iUS2LQ1@O1O4S2Mg00j3S2N!s8$g00jQS2Og00k5S2P!s;'k`S2Qg00l?S2RQ2Rg00l_S2Sg00m?S2TQ!sQ&Q2QQ!sG$Q!sB%cS2U!sB:nGS2V!tt%o2S2W!uT$!x$,Xg00oUS2Yg010<S2Z!sF$3O2S2[O4g010_S2\O7S2]Q!t29Q!t,$Q2[Q2YQ!sf&2!t-+^O4Q!sf%_O7g011?S2`Q2RO1Q!uE9!t4B!u6%IO2S2aQ!u+$1aS2b!tP'XO3S2c!tB+d!stBcg012DS2eQ!tw+O7O8g012k!s^,SO2S2fg013Mf0f2g014?S2gg014YS2hg0159S2iO2S2jQ1XQ!s9%Y!#GI$Q2iO3dg016E!u1%f1O3O4S2ki244__ff!z:$4i258__varmap!s8$5i265__wit!s5$6i274__x1!{W$7i284__x2!s4$8S2l!zt%!#B_10O2S2mQ1Hf0f1!#H}/Q2:f1!xw/nO2S2oQ1KQ2n!#IQ$!|N-7!s+$8S2pf0fFfGf>O3i297__arith!to$9i2:;liafast_de!u;%:!tA-fFQ2;O1S2q!#4M%q!#6''16dS2rQ1@fGQ2:fF!tg/sO1S2t!uR$X!{-$17BS2uf0!sd$fHQ2:fG!sW/vO1S2wO3i2;1z!v>$;g017bS2xQ2tQ1PQ!~E+2F!~'$Q!~3&Q!}{%!sl$yQ!}b&Q2O!yY9!z}Wa!|3$[!z_+z!|cEe!{['PO2!zb+S2{Q!|V+{O8Q2fQ2k!y`%!yT%!yK%!yC%S2|!y2'JQ1K!vY&O2S2}!wd,!ul$~Q1Kf!#:c&!xo/S30f0f!yM$H!w3-31O1S32f!sT$2129!xd&3g018E!wu%9]S33Q1@fEfGO3S34Q2s!sG$;6!s<&Q2sO4O6!xO+<SS35Q!sO%2Q2tO3S36eQ36g01=kQ1AfI!#MK,2v!#;,,!te&7!uU$38Q1FQ2wQ35Q!tQ%FfHO3Q2vO2S39!xv,!xy7M!xo,!wi>g01?;S3:!wt%g01?^S3;!#4Y,CO2S3<Q!#4Q%^!#4Q$3=O3O3S3>g01@AS3?Q!sh'Q!sc%3=g01@hS3!tj$3<Q10!uR%3S3A!sb%B!x{&!xiA!~~%!uZ&!v~$Q1bf0!#Hg%2n!vF%C!s;+2nQ!v['DO3!~[/f0fIp,1B!xX1!sz+!#Qy+!v}$O2Q38!xT$AKS3E!sJ43!#4=%@g01AgQ1Af!zU$FfJQ2:fI!x:/FO1S3GO5!~%%fFQ31!x$&2lQ2pf0fIfJfAO3!z@02!t>-31!uK+Hf0O6i2<1H!sN$<Q2r!w?$w!v>+f0Q2uQ32!yk'W!tZ$7O1g01BoS3IQ1!t`$JO2!s$$3!tf%!so5Q32f0!sE,g!sE%O2Q2u!sM$PO2Q2x!s1%!uG'|Q30f0Q3Gf3!|`3O6Q39f0O6O8g01COS3KQ2HQ1?O1S3LQ3L!~%$XQ1>Q3LO1S3Mg01CiS3NQ1AfJQ1aQ3HO1Q1FO4g01DoQ3Lf0O2S3O!#U\%@g01EQS3Pf0O1!|B,GfIO3!ww%3O2i2=2bs!uK$=O2!|QgQ3BQ!{h+!{n3<Q2^O3O3!|]'eO2S3QO3!{c[3DQ1b!{i-!#;]&e!x8%!{U0J!{U<3!#N7$!#ZV-H!sn-!xz&!sI3I!sI+!t^'<Q1YfM!#Yn&]Q1^O3S3RO2Q1af0O1!yT'fC!{4/F!{4+Sf0!#65%!sp$LQ!sb&Q3SO1O3!wd~!wd$2^Q3<!wd$!wYlf1Q1C!wY=L!#40E2:fJ!#3F+!vJ&!wS0fJ!t31Q!#4O22:fK!#41-T!sl+@Q3KQ1=!s%$Gg01FNS3UQ1Ag01GWS3Vp,2fxfPp,2PCfOg01H^S3WO5S3XQ!sD'0Q2hQ1<g01IoS3YQ2:fM!t</ZQ1IO2p,3PCX!so$n010!s#$20000S3[g01JLS3\fOQ1af1O1g01KTS3]Q1Fg01LQS3^fNQ3ZO1S3_O!}q$Q3WO5!#`1%!yG'0!yG$S3`!#aU$!#7I1Z!vA,1O3Q16Q15O1S3a!#Fc'MkS3bf0g01O8S3cQ3aQ3RQ!s/%!#b'/RO1S3dO1S3e!{K$!sJ4SO1S3f!sB%2FQ3aO1S3gO3!#;2$hO2g01OXS3iO3S3j!u8,2f!vQ$kQ1YfR!~'$3!#gR&>1r!yN$>O2S3lO2i2?1R!z>$?O!#G^$;!xg%g01P8S3mQ1b!w`$!s7$VS3nfLQ3TO1S3oQ2ug01Q3S3pQ28Q2:Q3o!#Va-O2S3q!#?m,:O1S3rO2S3s!vc%!#V5&I!x:1Q1d!zf+q!yv4Q!yq$Q!yQ03[Q!xf&!~q/Z!z_&O1S3tQ!xv$f!xd03l!uj&!ur2!#85+JfLO3Q3TO2S3u!tWN!t>'Q!v_-Q3nf1Q2uQ!vM'f1!vL3vQ!v9Nv!#<X$!uC>!#6p$3oQ1@Q2}!#64%5Q3uf4O6!#Ld+3uO2Q1KQ3u!#Fb&,3HPCg01RAS3w!|'+!},$!z]$;!{%'2!#hh31!s>33d!#gB'3x!s,%y!#gt0O1S3z!#85%{O3S3|!t>'3PCX!t?=!s2$!ss7}!ss&~O3S40O2S41!u;E2!s%11Q!t|%O1S42!t/243!t/%44O3S45!t|C!s/'!sn56!sn&7O3S48O2S49O2Q3wQ41Q49!z'7!z$&R!#6J$Q!xk$!#6B2Q!#6=$O!#6=,4:!#6=@Q3\fQ!|M14:!|M+!{28!|3,NfPO3Q4:O2S4;!{G/Q4;!{H24<!{HN4<!{H1!#7K'!#7A84:!#7A03aQ!#5k'!#5b$T!#5b-!#5]&!|D,f0Q!y?%3|Q40!wD>T!wD%S!wD?Q!wD/=!wDES!wD2=!wDKPfRO3Q4=O2S4>!wD1>!wD3?!wDO?!wDQ=!wDCV!wDAS4@f0Q3|Q2r!sZ${!s+$!#4++f0Q3{O3Q40O2!s;/44O3Q48!uW%A!x#AYf3fX!w|?V!w|/B!#_:$4C!x#%f3!w|5X!w|2B!w|KUfWO3Q4BO2S4D!w|1D!w|3E!w|OE!w|QB!w|C[!w|CF!#?A&@3HPC!sH$@i2A2PC!sJ$A!x2/Q3{!x3$S4G!x61Q3{!x7$S4H!x:&Q40!xx'~!xx,4!x{-~O3S4I!sk%4H!x~,7O3S4J!sj$!xx=ZQ3{fY!xy?W!xy/K!xy&Lf2Q3{!xv5Y!xv2K!xvKVfXO3Q4KO2S4M!xv1M!xv3N!xvON!xv%S4O!xyKK!xyC\!xy7S4P!#?^-!xl%B3PCX!s;$B!x#2Q3~!x$$!w}1Q3~!w~$O!#d#$R[Q2:fU!wG/Q!wG&Rg01S=S4S!s_$@Q!s?%3Q3Y!s1&!vH$TQ4CQ2hQ!sM,!x/$3S4U!y&>]Q3{f\!y&8f2!u/$!xh6\!xh12:fZ!u-/V!xwKYf[O3S4WQ4VO2S4X!xz1X!xz3Y!xzOY!xz'Z!xzKV!xzC_!xz9[!#<<,1!wB&2:fX!v1,!wN&\g01S`S4]g01TAS4^g01UOS4_Q1Af[g01V[S4`f\g01WeS4a!vM$cQ1@!tt$!s0$Q2:fY!w2/b!s>&!#wg+2FQ1@O1O3S4cO3O3g01XBS4d!s0$YOS4eg01ZZS4f!sX'!wS%XfZO3S4gQ4gQ1~O4g01\:S4hO4S4iO3S4jg01]Dg01^RS4kg01_`S4lQ1D!s%|FO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<g01`nQ!uv%!s9%=O1S5>!wc,O2S5?Q1I!#T9$b<!uI$EO1Q5>O2S5@O4S5AQ3cQ!xw$cJS5BQ3ig01dXS5Cg01eJS5DQ3rQ4kQ5?g01fXS5EQ1eO1S5FO2S5GO2S5HQ!sL,<Q!s?%IO2S5JO4S5KQ2FQ4^!y#$5L!#]#'!#7\'b!#\2&5M!#OR%!#az-3MQ!#am$]!#V^%Q1FO4Q!#a`+Q!#a[%4eQ!yg3Zf\O3S5NQ5NQ1~!ut+2:f[!{$-5OO6O3!|Q&=!#O,&fAQ1bQ5MQ1IO2g01gfS5PQ5MO1O6!tr<!#4E%g01hGS5QQ4`f]Q!|U94VQ!|+%Q4dO3!u414WQ4W!{i$Q!{d$5RQ5?!}{%2!uw=5QQ5RQ5@O2!uD/eQ!~<&Q4iQ5AO4eS5SQ4]Q4^Q4jQ!wd,g01iQS5T!#4E04b!#]6-S5UQ3sQ1^Q2A!#`T4!$#I$!#`YH2aQ2eQ!#mj+;O3S5V!#`FA!$'5%3sO2f0!#__$i2C7!#x8%!s7$CS5WO3S5XQ!#So'2uQ!u,$O2S5YO2Q1KQ5!#7o&S5ZQ5TQ1gQ3sQ!s`%[!s`0!s@$O2S5\!s`&\!s`+]!#e265O!vN1^Q!#l;,5!zM$_!#U~/1g!sH+!sp12:f\!zd/`!t#/f0O3S5a!sp'!#e2,3cQ2Gg01j8S5bg01jdS5!#7F$EO2S5dg01kMS5eg01l9S5fQ1@Q5dQ!sJ&!}q$gO3g01lbS5h!t?$!sy$Q5b!sN$eQ!sZ'g01mNS5i!#]<$n7S5j!sj$!#;H'5g!{F$!sl&!yE&!#j`$!#fw5O!#zbT3=Q3?Q2a!#zb&5k!#z$+!s^@!#lN7=!#gh-S5lQ!#ub/!s:$m!t8+n!#{/B!s+$!#h+02n!#<u$5o!x^/f1!x\&2!#=E-!xY,!sI&!yd$p!#>:/!#hZ+]p,1Bf4!#s~0Q5\Q2x!{B&!$#N<!$#Dw3<!$#D05q!$#DF!#yY/s!yB$!sf'rO7S5sQ!$1#_aQ2YQ!x2+!sSA5mQ2eQ!#4@'O7!x^C!x>$!#3?$Cf0O2S5t!$$n%uO2S5uO!$-o,5p!#3S%p!#3S%!xC/f0p,1Bp,2H!#mt1O3S5vO6Q2uQ5^!#4D%wQ2x!s4%!~c5!}b-i!s+$!}U%!y_$x!~O&4mO2S5yO3!sP'gQ5dO3S5z!}o&!sq2g01nXS5{!s1%o!t>%CO2S5|Q5yO3S5}!sp'!#3W$!#<a$O2S5~!t$%60O3S61!t'%!~r+S62O3S6!~xO!~K/!sH:!yFhl!yFIl!yF4S64!#3'O5o!yW,1O2S65!$/$%uO2S66O2S67!yZ,!#3B$2!#3B%3!#8x,68!#9y/69!z'%69!z'3!#3N;!z;%4!z;1O6i2D2H!#<f$D!s+$<!#5/&u!#Ab&eO2!t4$!#;1$6:e!sH&5QQ4iQ5HO2!s1'JO!x`$;!#@-0KO4eg01oj!#@,$O2S6<O6O6g020KS6=!sP+3cQ4^Q5AQ5LO3O4S6>eS6?Q6>g021XS6@!sg$!t$$\Q5RO3S6!#Fh%Q5K!sd,!#Ep+6BO3S6Cf0O4Q!t6%\Q5RQ6CO4S6DeS6EQ6Dg022lS6F!#NS%1Yf^!#te$6G!#QG05O!#Q8'!#u>1^!#sp&!#sh$O2S6HQ1hO3S6I!sO9i!sO+JQ1kO3S6KQ2AO2S6LO2fAQ6FQ6IQ6LfT!s1$KQ2AfSQ1^O4O4!$H'%!sz$!tr%!#El$^!#El95O!#El<!#Gn&!#El&6MQ5?!uX36H!t3&6MQ5I!sD4J!sD,!#L#%=O1S6NO1S6O!sT&2A!vW$2S6PeQ6Peg023GQ6Mf^Q3cg024US6QQ1@g0255S6!wE$Sg026CS6TQ1@Q6RQ1]Q5?O4Q3cQ6SQ!s=,fQ5I!s=6iQ6OO4Q2FQ6S!#@1$O3S6UO3S6VeS6WQ6VQ6F!}3+p,1BO2S6XQ1K!x`%!}Y$YO2S6Z!sL$!#88'`O2S6[Q1KQ5`Q1VO2S6\O2S6]!sM0!$OH-6^Q1!$MG/!#wp'8O1S6_O2S6!s|$aO2S6b!xy&cO2S6d!xo$XQ6Y!#8\$p-0Q!#>1n5qg026cS6e!sE7f3O6S6fO7!#6t+z!#5WBi2E4__p!$D8$E!t~&1GQ5tf1O2Q2~!#4U3Ef0Q6Y!#;i+!#A%0!umx6fQ5r!uM-5r!#7~G!uE,f1Q5uO2Q66!uE81HQ1C!yj'g!uQ:O4S6h!xN$]Q6c!s/$[Q6\!uhy2]Q!x71d!uhRQ2m!x/%o!uh:f^f]O2f^fU!u]1S6i!#F&_!$M:@!#JM06j!#JMH2c!#Es3T!#9&$k!sq+l!#DNG!#`$&0!#`$26m!$Ku$Q1V!#D<2f^f5!#D714!xm$bQ2!#8K$^Q6a!xvz!v5@W!s+$2O2!#Ib06nQ!~dR!yS31HQ22f0O2S6o!~f?25!#5~+fM!~i~!~i/!#L6CY!v8'4!$LT'S6p!v//!#LxQ8!#Lx,!#4$T1Hf0!tZ$S6!$Qd$f1Q6`O2!vp93!vp=O4Q1^O4S6r!#?>'!$`F'27GS6sQ4`f_!#?@:`!#?@<!#`<$[f]O3S6tQ6t!#?L-uQ5;O2S6v!#FE%v!$eZ%!#<//6sQ6uQ5=O2S6w!sO&w!|[$!sO86NO2S6x!sO&x!v-$O2!#?`,yeQ6yeg028QQ6uQ3cQ6Qg029`S6zQ1@O2S6{Q6TQ!s4$Q5;Q1u!#?=%!s=/=Q1V!s=56NQ6`!#?T%{O1S6|!#?W&}O2S6~eS70Q6~Q6F!{u,1I!vP7]f_O3S71Q71Q1~Q1Ef0O6S7!uj$KQ7!#VO$LO1S73O2O2i2F1x!xY$FS7!x/%!t-;!sz,!#O#$!t#%5!t#&5!$S\+!sr$6!srJF!sm%!$fR%77!sm28!smI4m!sm%!#LF%79Q!uU%!sm':!#AI$7;O2S7<O!$NX$2:?S7=!su,f0!#dQ%!w'0g02;]S7>!sN1S7?!t9&?!t90eQ74eQ6FQ76Q7<!t5%=5Q7!t':Q3!sB'S7@!sw&@!uy0eS7AQ76!sz%8Q7;Q7AQ78!s6%:!#;[%7=Q1~!t0:7>!sB&S7B!t0&B!u%3:e!#J:'O!xs3g02>SS7CQ4`faQ!#r^;^!#P|,7D!~6=!wy'!~&'7E!zb%3S7F!tm&F!tm0!xo37CQ7E!zB-3S7G!s_&G!vX0!s_:F!sZ%H!sZ&H!sZF!yt$3S7I!sZ&I!to1!#3%&O2S7JeQ7Jeg02?^Q4`f`!vO=]!#>-,!#5\A\f^O3S7KQ7K!vX,!#3I21EQ73!s=6!#oG%1P!sB6F!s=84m!sp%!#43&O3O2S7LeS7MQ7LQ6Fg02@mS7NQ1Af`Q7EQ6Tg02B;S7OQ2hg02CGQ!#sk%CO3S7PQ3iO4S7QO4S7RQ1GQ!sb0Q!s]$Q7PQ2!sM$SO4S7T!}h&U!#r{37D!#r{&7V!ws'J!wv$!#jI1_!zQ/W!s[+XQ1C!#W9%O2S7Y!|B$;S7ZQ6F!xe'VO2S7[!s{&7V!sX,S7!#H,0!#_?;xQ5gO3S7]Q60!#^v&!#]q'!#]io!#NW;Q!#NR94O6S7^!#?cKaQ2YQ!$_v'S7_O8!#]ZH!#?^0!#]c&65f3O!$yL$I!#]E'68!we$S7`O2S7aO2S7b!#]&:!#@#'6Yf`p,1Bf7!#M2$5!#@$-S7c!woC{!s+$|!wo&d!wo$S7e!wr~!wr;7^!#P\0!#nhFBQ3<O3Q2Y!#b@+S7f!wb`f3Q66!wb&bQ7a!{]/g!wUEg!wU@hO4!|['IO2S7iQ5PQ7VO1S7j!$L2-1bQ5QQ7EQ5?O2S7k!sU&l!tf,k!}w1meg02DSS7nQ7EQ7PO2S7oeQ2hp-0g02E^S7p!#3i&QO3g02F;S7q!#4/&g02GES7r!sI-S7sO4Q!sv&sO2!$1F,101S7teQ7R!#<p$TQ2A!#4P%!#4<'7YQ1GQ2@Q!$VF%2GbS7uQ1Afa!$^7%g02HbQ2:Q1C!#}W%S7vO4Q2i!$68$!#4A&w!#\P%7[Q7\O2S7x!t$/Q!s{%`Q1a!vg$!#~C$2iO3S7yO2S7z!#lo/!#jh~!#jh77_Q7fO7O8S7{!#ilR!#iM$7bQ7gO!#hl>!z00!#hl/Q6FQ2@Q7y!$$%jYQ3<O!$#sA2@!$#k&!s+$CS7|g02IBS7}!z-&VQ1FQ7cQ7h!tf%g02JWg02KBS7!$,e+1F!{U&!$8b&CO2S80g02K\S81!#=?%7~Q3IQ1Hg02LA!sb,!sZ&!$kY$!#VS,FQ1C!s<'!sv$2O<!v5bX!v5I80!v5'!wj&CS83Q1!%6K&7Xg02LcS84Q1;f0O2S8!#Ju%85!~P$XQ!$nN&S86f[f1g02MM!#3:&!#>2-`!#>2,87!#>2&88Q!t&%!s=$9O2S8:!t,$9Q1bQ88!t,$S8;O2S8<O2Q1GQ!sG2!#pL$O2S8=g02N4Q8:Q8<!sL4!xm$!#HQ$CO1S8>O2S8?O2g02N]!sZ$:Q2gp-0Q8:O2Q1X!s1%Q8:O3eO3Q81!{i&1K!ss0K!s=%g02OCQ1Kf1f0O2O1i2G1y!sJ$G!sP&89Q89!xS&89O2Q8;Q8?g02Oa!t$'!s%/b!t40!s19b!sS&!s{$g02PG!t[+PjQ1b!t[&4O2i2H1m!s]$Hi2I1n!s1$IQ88Q88!tb'8!um$!s1%Q88O3eQ3JQ8>g02QN!#En&!#=E$I!{D$!tc86z!sv&3If0O1!#Lg+!{J$82O<OBO<O6f0O4S8@Q8=Q2=Q2?Q2CQ2DQ!%70$28O2S8AQ!%6}'2!tk$K!s1$9!#3}0S8B!%6@%!%6h$28!%6h+!tJ$1S8!%6b0!sh0!sF$!tF'!z`-E!tK,!}_-!$4@$7!tP3F!tP0!sV&!tU5G!tU0!sm0!sF$H!tU'UO2S8I!tP-U!tK+!#bQ/!tK$J!tK1U!tF5K!%9Y0V!tF3L!tF&6_O2S8M!tF,6_!tF+!#\s/!tF$N!tF06_!tF5O!tF0!#]]11S8P!#@t+!yo&!#D61y!#D?3~O3!$$$$8Q!$%&8!$%a&nO2S8R!s:&7]!s[$!#Id3!#Dr-IQ1@Q2Kf!s1+!#6m$f3!%0k%4!|X$4S8S!$0Qw!$u71!%'<$!%:3$RO2S8T!%'G$8UQ!%&f%8VQ2Y!%8M+!#8]A^Q2e!t3&8V!$5Q$!$%2&S8W!#GCC!t&?8U!#ko08X!#H:Y!#M'96O6!tOBT!%=X,1!}x+Y!t_+Z!#I7-!wc:_!v_M!$~c-8YO3!vj0[O8!#I`Ji2J4__x!$|Y$Ji2K4__x4!s4$K!s+$E!|-3!#<E&f0Q7`O2S8\f!#4E$f1Q1bQ8\!#;T,]!#o#+4!#5/-^!#o&$8_Q1Gf6Q1Hf5f4O2S8`!#<M$1Hf3f4!s|%4Q1bf3Q1c!s{'a!#Cw1!#C}1!s+$J!s+$K!#KD'!#Ac+flO2flfk!#>1%=O2S8bp,1Bf;fCfcO8!#?p$i2L7__sat1!vY%Li2M!s7&!vd%Mi2N!s7&6!s7$Ni2O!s7&7!s7$Oi2P!s7&!s{%Pi2Q!s7&!#D/$Qi2R!s7%2!#A7$Ri2S!s7&1!s7$Si2T!s7&!#r/$Ti2U!s7&!#k1$Ui2V3Hx!sf%VO2i2W2Hx!x%$W!#;=$O8O4O4Q7iQ!#Ma&7m!#JG;lO1Q!#K3/S8ceQ!#L~+Q7PO4S8d!#MX%Q!#MS+SO3!sN0r!s?-S8e!#MI'8e!#MI38feQ7T!#bD&g02R3!sn+3cQ6Q!sq%O2S8gQ7QQ3cQ8gQ7SQ2FQ8g!#6C$S8hO4S8ieS8jQ8ig02SBS8kp,2fxQ1Ag02TTS8lQ4vQ3cQ2hQ3iQ2FQ2hO1O3S8mQ3cQ1>Q6RO1g02UnQ5!};$F!s;'!sM%nQ6UQ6}Q8hfb!#`E37W!#`9%S8oQ4d!#`:6^f`O3S8pQ8pQ1~O4S8qQ4hQ3z!$sV%3z!%ah&;Q3z!%c}$8rfaQ3Wg02W9S8sQ5EQ3}O1S8t!v;$RQ4l!#IQ$!s4,!$;J%!s9/F!s4/4m!s40n!s40o!s40p!s40q!s40r!s40s!s4+6O!s=-u!s=+5G!s/'I!s/%g02XHQ4kg02YVQ5@!$U'$g02ZdQ28g02\2Q5@Q6O!zG%!#q{$5E!$Ig'1O2Q8uO2S8v!t$&8u!tH-z!tm0{!s40|!s40}!s40~!s4/50!s40!vs052!s403!s404!s405!s406!s407!s408!s409!s40:!zQ%!zN$3!s$aS8w!$53$]@S8xg02^L!#el&FQ8!~`$FQ8x!{]%yQ1DQ6NO1S8z!t]$!#ty1!%nkC!s%~!s%7O!$|o0!s$3S8{!sGA!s$ES8|O1!#wg8BQ!t,$!#wl6!#k,7!%[S$2Q!sx$1S8}!#km<!sB8F!s=84m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!xQ952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=%!#s1,!s$`S8~Q3cQ7OQ7P!s/,2FQ7OO1O3S90O3S9!#5y$Q!sD$OO2O1S92Q90!tk$Q!s%'RQ1@O2S93Q6zO2S94Q6RO2S95Q6TQ!s4$!s/$3Q6z!uF$R!uF$?Q1IO4!#dx$5@!#5z$95!tJ%6O9S97Q6CQ2g!$+&$_XS98Q2H!$Ig$2S99!sz$!s9+Q!sU$O4S9!#[4$Q99g02`gS9;Q1AQ!#@;$2iQ8mQ8ng02anS9<Q3z!#?j$g02c@Q1@Q8oO2S9=Q8hO5S9>Q!$K$&8Q9:O3dQ2jg02c`S9?Q16f0O1Q16!$iM$!$GK$6f2O1f1f0!$f]'84f3f2O2!s/%1O2O3S9!&%j'!sI'2f1!sI%2f0O2!sc&6f3O1!sA$!$[~%S9AQ9!$:#$6f4O1!t$$!sB&g02d>f2!tJ%f0n20!#DF&12!s-%0i2X2b!#Z^$Xi2Y2b!$C?$!#w=$IS9BQ!uM49ApB112X!s+$Y!s+$IS9Cf0Q1;Q3{Q1aQ3zO1S9D!#[l&z!#\d+4!sK%!uO$Q1;Q9DO2O3d!#bw%<S9Ef!v;$!u&$L!%FN02dbS9FQ4`fc!#}o987!#}cB_faO3S9GQ9G!$%=,9Hg02emS9IQ97O1S9J!wt%GQ!%D~&Q!%Dy$2g7S9Kg02hEQ6Ug02iSO2S9LQ9!%%_%iO3S9M!$M3%!$x1$e!xP'N!#Mc,>!uH%j\S9OQ1AfbQ9HQ97O4!$|:1cQ8rfbQ3WO5S9P!$|=,!$N4$!u/$kfS9Q!u/&RO2O1g02lnS9SQ9Hfbg02n;S9T!sG&U!%-R'!#OV$!xW$?!%'j1!w+%d!$%u<a!$%uL`fbO3S9VQ9V!w8/WQ!w'0!vR2f!vR'X!vR2Q!vM%cQ9W!vM7dQ3{fc!vM&Y!vM5WQ!v@%Q9SQ9WfcQ!v-:!%$l=eQ3{fd!t1&Z!%EJ-~Q3\fd!%$V3b!#TH,9[!%$VJafcO3Q9[O2S9\!%$S/9\!%$S19]!%$SM9]!tM$3S9^!%$SI9[O!$\i&O!%$S8g!%$S79_O!%=i-!yp/f!yp=c!ypMbfdO3S9`Q9`!yp/a!yp@h!yp'b!yp9eQ9a!yp7fQ3{fe!xe&c!yp5a!yp/afe!yp5!uu,g!uu=d!uuMcfeO3S9dQ9d!uu/eQ9Jf1!uu51Y!#9b$Q1Yfi!u{'f!u{9fQ9e!u{7gQ3{ff!u{&g!s=+1!u{'e!u{/eff!u{3!|e>iQ3{fh!t%&h!|e4h!|e4f!|e/i!|eKefgO3S9jQ9iO2S9k!|h1k!|h3l!|hOl!|h'm!|hKi!|hCk!|h9n!|h0!yk%i!yk:9i!y_=9jQ9j!yS/oQ9Jf3!yS86!yS'l!yS'p!yS9iQ4`fj!{I=g!{IMffhO3S9qQ9q!tt/r!zZ7jQ3{fi!yW&s!s=+4!zZ'r!zZ/rfi!zZ4!ui57!ui'm!ui't!ui9jQ4`fk!ui=h!uiMgfiO3S9uQ9u!ui/v!ui7kQ3{fj!ui&w!s=+5!ui'v!ui/vfj!ui1!}C>mQ3{fl!t#&x!}C4l!}C4j!}C/y!}CKifkO3Q9yO2S9z!}@1z!}@3{!}@O{!}@'|!}@Ky!}@Cof!uR$}!}C5~!}C0!yY29!yY$9}O3S:0!yS9mQ4`fn!yS=k!ySMjflO3S:1Q:!$Hs-:2!yS7nQ3{f!#4X$S:3!s=+8!yS&:2!yS-:2fm!yS2!u5+nQ4`fo!u5=l!u5MkfmO3S:4Q:4!u5/5!u57oQ3{fn!u5&6!s=+9!u5'5!u5/5fn!u5/!{`>qQ3{fp!s}&7!{`4p!{`4n!{`-:8!{`KmfoO3S:9Q:8O2S::!{c0::!{c2:;!{cN:;!{c&:<!{cJ:8!{cCs!#9}7:=!#9}0!x}$pQ4`fq!x}::8!xq=:9Q:9!xe/>!xe7rQ3{fq!wf&?!s=+<Q!$u_'r!zI=o!zIMnfpO3S:@Q:@!tb/A!yl/Afq!yl1!tx0sQ3{fr!tx&B!s=+=Q1a!#mv$:CQ3\fr!wX42:fp!yk/!$MG&!%>'&!yp8!u96ofqO3S:EQ:E!%@z-:DO6S:F!z01F!z03G!z0OG!z0'H!v%&S:I!$2K'!v4%!ux3!wr%s!y>;!$W%=!uG'!wZ+JQ8t!wZ+JfrQ8yO3S:K!w]9tQ3{fs!w]&L!s=+>Q!wU%s!wU7q!wU/M!$:5&:N!$F[$:O!w[NpfrO3S:PQ:P!w[0MO6S:Q!w[1Q!w[3R!w[OR!sZ%SO3S:T!v&&!}w%ef0O1Q:I!%ps%:O!t}$!vD0uQ3{ft!vD&U!s=+?!vD&t!$G0%!umLqfsO3S:VQ:V!%HF1r!vz,O6S:W!uy1W!uy3X!uyOX!zV'Y!uv+012;f0Q:NQ5PQ:NO1S:ZO6!zc'!x~::NO1Q!vh%[!yl'9BQ!#^2'~Q:!$By&3}O!#^&1~!#^&':C!#^&/!#>c&!#z7$}!#z7,}O2dO3Q:C!&'4%<Q:CQ1<!wj2wQ3{fv!wj&\!s=+Af0Q3\fv!#:H3t!{+/]!{++^O1S:_!x8LsfuO3S:`Q:`!{#0]O6S:a!x+1a!x+3b!x+Ob!x+%!uW&cO3i2Z1b!x1$ZS:df1Q3~f0!x'+!uv'vQ3{fu!s\&e!s=+@!#=X%u!v64s!v6/f!#=XA!v06rftO3S:gQ:g!v00fO6S:h!v01h!v03i!v0Oi!{6'!#Ij$O3g02oDS:k!#@\:xQ3{fw!v&&l!#@\3w!v&4u!v&/m!y:+n!#@_CtfvO3Q:mO2S:o!uj1!&#r2:p!ujOp!uj'q!#@\JmO!#@\&S:r!#@_9z!#@_8s!#@_&!%6C$!~t&!|j-!vW&vQ!|@;35Q:`Q:]O2S:t!u~1t!u~3u!u~Ou!u~'v!u~41YfA!&5s'!v,4]O!#Cc-S:w!v,01YfC!#RD&y!v35S:xO2S:yf0Q6FQ:wQ:xg02o^!tE+1`Q3aeS:zO2S:{!#=p+w!#=p:]!#=p=!#3[%!#=p%g030<Q8wQ:z!}H&!uU%:^!uD&S:|f=Q:zO!$S4$<Q:|O2!&9%':{Q:|!#6?'!sa&n!sa&!s9$X!%ng$!vS62:fv!#:6,!v_/!#4-$g031!$q_$!t%%!si2:m!%Nn/:r!$Tg&<!v{%Q1a!&?Ei!%QK-3>!&:I_!%Dn$!&GO&!%P~0Q3C!ux%3!y-$!$Z`+wp!&:R3O8Q1YfB!zP$!&Eg$[3A1!sI%[!z;%f;f1g031cf1Q3hQ3hQ2jf0O5O2i2\2Hr!tl$\!s+$>O4S:}O4O4i2]3Hms!sn$]!#<1$!s2%i2^4__rc!s4$^!s\$]i2_4Hinv!s4$_!$RC$n211!|m$1012!|v&!sF$<i2`3Hf!tE%`!sSEa2H!&6j$a!sRC!#3T%!sL&0!sL-12F000i2b1e!u-$bi2c4Hso!wx%ci2d3Hfb!s3$di2e3Hv!s3%ei2f5Hpin!v#%fi2g4Hsc!$?F$gi2h3Hs!v$%hi2i2K!&U{$i!$c>$334S:~Q4\O1S;0!%a&,!%G0'BQ2iQ5CQ5HQ5JO4S;1!#{6'3S;2Q!%a`-!sB,Q5XQ5ZQ5[Q!%^B'!%]~$:~Q5_O!#yJ$!%]v0:~Q5a!s@,!$lZ?7dQ5d!$q=]g033MS;3!|V85kO6S;4!$KVY!$_GE!&a]+;5Q7^O7S;6!t<+!tc;nO6!$l{\g0341S;7!#3s$S;!%&e$!$H1+2O2S;9f3O2S;!&E9&69!$r,%!&Dc$!sc'!s+2!$mN41Hf]f\O2!%P8&fT!$mQ0Q5\Q5vO6Q!%W@:1!$r9<8RO3Q61!$Ts:!$UG'cQ1@Q4p!u/$!%WN+!$Tp,S;;!$Ts2!$Tn/2!$Tn%3O2O4f!$du'O4S;<!$TxB!yQ\;5!$P]D!$Qi'[O2S;=!$PR+;>!$T>_;=Q2eQ!%@<+;?!su+64!$QTL!s+$J!x7,!z$%;9Q1Hf2!vl$2S;@!$P4%VO2S;A!zI'C!$y>$Kf3!%MB$;BO2S;CQ!$sP-1bf4!#Eo%5!#Eo,;D!%Wu/;E!so$Q;!&0n&!zx8!z~7Jf0f\!zw,fY!$nG$7!z~/O3O!$PN$!%X/&:~Q6:O1e!s/$;O1!%WU/;1O4eQ!%WH$Q!%WC6;2O3O4S;FeS;GQ;FQ!%W>$!%W1';1Q6BO3S;H!%Vv2;HO4S;IeS;JQ;IQ!%Q9'6ZQ6dQ!%J$7!%G`&!$|3<g!%$n@!|99K!|21!|/D!#5986jO6!$|_\!%BRE!|=-!t6C!{e/l!{eR!#6x,6m!#66'!$|~$1Hf1!'8Y&!{P$V!zi%68!$ez3!#6a?!#7`'^O2f]f^f5fUfZ!zW&!%Iz,!%Bf$!%@:%Q6~eS;KQ6~Q!%1q&Q7RQ!%0b'7VQ!%/\$7[Q!%/>,!uE-2!$yiM!#5]D;!x][!%/2<5O6S;L!xN-!%-]$!x+Oi2j4__p!#O^$j!uv0;8Q;:!#4^+2O2f5O!%-z,3Q1WQ8^!#V0&!x=H!s+$jf0Q6YQ1Hf`f_O2!${M&fW!#4-5S;M!}{3!}~6}Q7e!}~=!#:cf!#9gD!|S-!#;OQL!%/f0!%/-$!#9zP!}A3!x,&@Q;A!$cJ$;BO!'2r'!#9M%;!%9A';N!%/S,;O!#97L!}Z+6gf_!x6,f\!x8%8!x81P!$`u,7meQ7oeQ!%,e<!%+n$7xQ!%+811@Q!#@],!xJ~!xJ97{!#>^_!wY%!#>#-;NO2Q;O!#=NQ!w46!|F0!%+o+7|Q!%'F0;MQ;PQ!%$Q$!%#w$Q!$y[48AQ8BQ8CQ8DQ8EQ8FQ8GQ8HQ8IQ8JQ8KQ8LQ8MQ8NQ8OQ8P!uZ,!}T6!#Ev$oO2!}e,!$sq-!sU28RQ!$tg+!$t56!$sdD!$qdD!#='98X!#='[!#LxE8T!#WB&!$p}/!$ovN!~L-K!w:08]Q8_!#<m-!#;}-5O2Q8`O2Q!$n[Nf0!$nF$bp!$n<+!yy/L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!#bG%!$lq88ceQ8deQ!$k>0Q8ieS;QQ8iQ!$jV+Q!$jQ-2!$jQ-;RQ!$j,0!$ik$!$iG'!$i,%Q!$i$%zO1S;SQ8wQ8yQ8zQ8~Q91Q!$TH$96O9S;TQ;HQ2gQ!$S,3!s@$O4S;UO!$S,%Q!$S$1!tZ%!$RZ/;U!$RZ$Q!$Np<Q9FQ9HQ9IQ;TO1S;V!$Mk7Q9KQ9LQ;!%Zx$3iO3S;WQ!$MC3Q!$M>,;T!$#>'!$M&7Q9Q!tA&X!$5U'HfbQ9T!s=&YO!$LsH9WQ!u+0;WQ!$KX?!tg/!$KD7!t_-WfcQ!tW:!$-^5!$K00{Q!$I4+!$H5:9a!u25!$Fr>!u2/!$F^7!u2-afe!u25!tF'eQ;V!$EW,;WQ!$E=?!tF/!$E%7!tF-eff!tF3!vJ7h!vJ2!$Bn'!$Ao49oQ;V!$A$,;WQ!$@f<9r!t|0!$?K7!t|-rfi!t|4!t4,!$?1;9v!t40!$=n7!t4-vfj!t41!v07x!v02!$;^'!$:\4;WQ!$:H<:2!tj/!$9,8!tj,:2fm!tj2!$9,,:5!sr0!$7j7!sr-5fn!sr/!u\6!$7V0{Q!$5W+!$4X9:>!tP0!$3U4:A!tP/Afq!tP1!s]%!$/@-9DQ!$/k+;Z!$/kD:JQ;S!t0$!$-o2!$$[/9DQ!$+37;Z!$+35!$'w/9DQ!$%u7!$%m:9DQ!$%[,E!#qC%8rQ9D!#qC'9DQ!#}V${!#}V,!#}B0{Q!#{''Q!#z~4!#zj0{Q!#xk+!#wiF{Q!#vC+:yf0Q!#mv$pB!#mo2!s+$!#mg%!s+$_!#l^G`!sLH!#mRc!tl$!#m'$!#l_$d!s+$!#me$!'G_$g!s+$hi2k3Kn!#lx$kf0O1n10212Z12>01021112b1112I!sU$Z!s+$>!sT$@!&jQ%0f1O7!te-@!&pH$0!&yX$!sA'!uHC!&S\$9Q1GQ45Q48Q4@f0Q45!y,&44!s+$A!s@$F!#3I,@!se$!&hP044!&hP$;[!&hP144!&hP$;\!&hP'8!t/'7Q1!&hP&;[Q!&hC&;\Q!&h6E44!&h6:4Lf2Q44!#}R1!&f/+!&e04!s4$B!tX,!u0&7!&e%,;\!s<,!&e%&Q4RQ!&dB-!&d4A44!&d4<47!u$6!&b5'!&a614\Q6?Q6>Q6EQ6D!#bY%!%tA$!#\H$8j!#El78m!#EY=43!$4i%43!$4i+43!%/z$;]!#Es-46O1S;^!#Es>_!$r7%!#Es4_!$qz$;`!#Es:!tt%9<Q43!tz&!$qc&;a!#F/-`!#F/&!$7`+44Q1aQ43O1S;b!#}z%4!x/$!$7h,44!$7h';b!$7h/S;c!#FzE_O1S;d!#Fz?d!#Fz,e!#FzA_!$G:3cQ;]!$m:&;f!yC-!#G6/!tU$g!#G63!s=$h!#G6M!u@/;e!#G6A!t{5dQ44!$kh&;i!t{5WQ!ts-WfcQ!tk:!$kh?44!$kh&;j!t1-47!#G^I!uZ3!#G^?!uZ5fQ44!$gR&;k!uZ5a!uZ/afe!uZ5Q!#Gr+d!#Gr-e!#GrA!tZ5gQ44!$f1&;!#<e+!#H--g!#H-0h!#H-B!sj'iQ44!$f1&;m!w-2!#HBAd!#HB-e!#HBA!uL5jQ44!$`{&;n!s=+!#HV-g!#HV0h!#HV7e!#HVA!tH5kQ44!$_Z&;o!s=+!#Hj-g!#Hj0h!#Hj@!sh'mQ44!$_Z&;p!vl2!#H~>e!#H~A!u:5nQ44!$[A&;q!s=+!#I:-g!#I:0h!#I:=!t-5oQ44!$Z:&;r!s=+!#IN-g!#IN0h!#IN>!sf'qQ44!$Z:&;s!v@1!#IbG!tx5rQ44!$VM&;t!s=+!#Iv-g!#Iv0h!#Iv2!sZ'sQ44!$UF&;u!s=+=Q1a!#;G%v!#J:-w!#J:1!sY3!#J:%^!#J:7!sP'tQ44!$R'&;!#OJ+>Q;v!#JN9w!$O[?44!$O[&;y!s=+?!st$!#JbA!tL4!$M?647Q;v!#<U&6!#<U27!#<U+v!$M?<46!#?T,6!$M?$;v!#Ka';vQ!$M?544!$M?&;zQ:c!$=\&S;{f1Q47!$Jd744!$Jd&;|!s=+@!z&$!#LH=!sO'xQ44!$HH&;}!zj2!#L\A;z!sV+A!sV$!#L\~!#L\~!#L\X!sp$i!zm%0Q!$&D$!$%j-!#{Y-!#d}9!#dj?43Q!#Eu13O1S;~!#Eu=<0!#dj:!s@$O4S<1!#dj@!#Ea/<1!#Ea%!#DnF<0O1S<2!#Dn><2!#Dn+<3!#Dn@<0!#5['!#DZ;!tA%4!#DZ2!s=%5!#DZL!u+0<3!#DZ@!tg/!#DF7!t_-WfcQ!tW:!#965!#D204!#D2H!u24!#D2>!u2/!#Cv7!u2-afe!u25!tF'eQ<2!#Cv,<3!#Cv@!tF/!#Cb7!tF-eff!tF3!vJ7m!vJ2!#CN@<2!#CN,<3!#CN@!t|/!#C:7!t|-rfi!t|4!t4,!#C:>!t4/!#B~7!t4-vfj!t41!v07p!v02!#Bj=<3!#Bj@!tj/!#BV7!tj,:2fm!tj2!#BV0!sr/!#BB7!sr-5fn!sr/!u\7!#B-/4!#B-G!tP/!#Ar7!tP-Afq!tP1!s]%!#A'-;b!#AV,<6!#AVH~!#AV7!#?t0b!#AB8<6!#AB5!#A-0b!#A-Qb!#A-,;c!#@F%;]Q;b!#@/+bQ!#?\$4!#?\,!#?H04!#?H?!#?404!#?4Q4!#?4~!#?4~!#?4_!#dc~!#dcF!sD-2!s/$!s'$i2l1o!tF$li2m3Hg!$%r$mQ3of4O6Q3^Q3oO1g034NQ3o!$2c%!'vE'_f7O!'mC0!&dU^!%vm9nQ6pO7S<!$'t+<!'%/J6oQ!&\N$GQ!&`M$1O2Q1Hf1!&^F$!%}~-7f0!&\T,<O!'xl4!$_E-fKQ!'4g0!$A>$<i2n3H!$\W%n!s9'o3Hr!y3%oi2p2HF!s2$p!w0'!#P{;I!x[%!#4?$!}$-2!'Pi'sQ!'[SCHQ!$aP1fF!u1/!$jt+^Q2tO1O!'o0;1`O!$f\72s!ss-O3!#DL1!'nF%`Q!'nO-3e!+Qk+3e!#MW$!sF0!+S$,3!+S$$Q!'nk&!#E;%!th&!$ji$K!$ji6!#9%+ei2q4Lil!}i%qi2r4Lai!s4%ri2s4Ln!s4&si2t3Lh!$]n$ti2u3Lw!s3%ui2v3LI!$0s$vi2w5Lstrm!s5$wi2x3LH!$N\$xi2y3LPV!s3$yi2z2LW!s2$zi2{2L!$1>${i2|3Ls!xq%|i2}2Hk!t|$}i2~3H1!}n%~i303H13pB013!s9%ni314Hmap!s:$1i322Hn!s2$2i332Hg!s2$3i342Hc!s2$!%}?$Ii351!t1$35i361!sN%!|;%Hi374regs!s:$7o").
Qed.

(* [comment removed for export] *)
Lemma hl_loop : forall cnt regs m (g : Z -> Z) k n,
  k = Z.of_nat cnt -> 1 <= k <= n -> n < 2 ^ 31 ->
  cells DPImg.psegs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) ->
  mapped m B (2 * n) ->
  getr regs 12 = zw (B + 2 * k + -2) -> getr regs 13 = zw (B + -2) -> getr regs 10 = zw ws ->
  exists R m', msteps DPImg.psegs (mkst regs PC m s6p_rom) (mkst R PCX m' s6p_rom)
    /\ cells DPImg.psegs m' B 2 2 n (fun i => if i <? k then shv (g i) else g i)
    /\ agree_out [(B, 2 * n)] m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r [12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HB HFW HPC.
  induction cnt as [|cnt IH]; intros regs m g k n Hk Hkr Hn Hc Hg Hmap H12 H13 H10; [lia|]. open_fw.
  destruct (hl_step regs m g k n Hc Hg Hn Hmap H12 H13 H10 Hkr) as (R1 & Hms1 & A12 & Hfr1).
  pose proof (shv_range (g (k - 1)) (Hg (k - 1) ltac:(lia))) as Hsr.
  assert (Hc1 : cells DPImg.psegs (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1))))) B 2 2 n
                  (fun i => if i =? k - 1 then shv (g (k - 1)) else g i)).
  { replace (B + k * 2 + -2) with (B + 2 * (k - 1)) by lia. apply cells_write_cell; try lia. exact Hc. }
  assert (Hg1 : forall i, 0 <= i < n -> 0 <= (fun i => if i =? k - 1 then shv (g (k - 1)) else g i) i < 65536).
  { intros i Hi. cbn beta. destruct (i =? k - 1); [lia | apply Hg; lia]. }
  assert (Hag1 : agree_out [(B, 2 * n)] m (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1)))))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; cbn; lia. }
  destruct (Z.eqb_spec (k - 1) 0) as [Kz|Knz].
  - exists R1, (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1))))).
    split; [exact Hms1|]. split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc1). intros i Hi. cbn beta.
      destruct (Z.eqb_spec i (k - 1)), (Z.ltb_spec i k); subst; try reflexivity; try lia;
      replace i with (k - 1) by lia; reflexivity. }
    split; [exact Hag1|]. split; [intros x Hx; apply wbytes_grows; exact Hx | exact Hfr1].
  - destruct (IH R1 _ _ (k - 1) n ltac:(lia) ltac:(lia) Hn Hc1 Hg1
                 ltac:(apply mapped_wbytes; exact Hmap)
                 ltac:(rewrite A12; f_equal; lia)
                 ltac:(rewrite (Hfr1 13%bv eq_refl); exact H13)
                 ltac:(rewrite (Hfr1 10%bv eq_refl); exact H10))
      as (R2 & m' & Hms2 & Hc2 & Hag2 & Hgr2 & Hfr2).
    exists R2, m'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc2). intros i Hi. cbn beta.
      destruct (Z.ltb_spec i (k - 1)), (Z.eqb_spec i (k - 1)), (Z.ltb_spec i k); subst; try reflexivity; try lia. }
    split; [eapply agree_out_trans; [exact Hag1 | exact Hag2]|].
    split; [intros x Hx; apply Hgr2; apply wbytes_grows; exact Hx|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End SlideLoop.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition LREGS (regs : bvmap 5 word) : Prop :=
  getr regs 8 = zw S /\ getr regs 2 = zw (sp - 112) /\ getr regs 20 = zw (S + 5932) /\ getr regs 21 = zw ws
  /\ getr regs 22 = zw 3 /\ getr regs 23 = zw 2 /\ getr regs 24 = zw 261 /\ getr regs 25 = zw (ws + -262)
  /\ getr regs 26 = zw 1.

Lemma LREGS_via : forall regs R (l : list reg),
  LREGS regs -> (forall r : reg, reg_in r l = false -> getr R r = getr regs r) ->
  forallb (fun r : reg => negb (reg_in r l)) [8; 2; 20; 21; 22; 23; 24; 25; 26]%bv = true ->
  LREGS R.
Proof using .
  intros regs R l (A8 & A2 & A20 & A21 & A22 & A23 & A24 & A25 & A26) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X20 & X21 & X22 & X23 & X24 & X25 & X26 & _).
  unfold LREGS. rewrite !Hfr by assumption.
  split; [exact A8|]. split; [exact A2|]. split; [exact A20|]. split; [exact A21|].
  split; [exact A22|]. split; [exact A23|]. split; [exact A24|]. split; [exact A25|exact A26].
Qed.

(* [comment removed for export] *)
Definition LP : list (Z * expr) :=
  [(8, EVar 32); (2, EVar 33); (20, EAdd (EVar 32) (ELit 5932)); (21, EVar 39); (22, ELit 3);
   (23, ELit 2); (24, ELit 261); (25, EAdd (EVar 39) (ELit (-262))); (26, ELit 1)].
Definition LB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537)].

(* [comment removed for export] *)
Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 112) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(* [comment removed for export] *)
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P20 & P21 & P22 & P23 & P24 & P25 & P26).

(* [comment removed for export] *)
Local Ltac trim := clear MEMCPY MEMSET ADLER HROM.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition moreof (s : deflate_state) : Z := 2 * ws - ds_strstart s - ds_lookahead s.

Lemma h_noslide : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) ->
  ds_strstart s < ws + (ws - 262) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x64)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x170)) : word) m s6p_rom)
    /\ LREGS R /\ getr R 18 = zw (moreof s) /\ getr R 11 = zw (ds_strstart s)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HW HK HL H10 Hns. open_fw. open_wf HW. open_lregs HL.
  destruct HRI as (Hz & _). trim.
  cellS Hz dsl_strstart C172. cellS Hz dsl_window_size C104. rewrite Vwsz in C104.
  cellS Hz dsl_w_size C80. rewrite Vws in C80.
  run 30%nat [true] [RVal (EVar 42); RVal (EVar 39); RVal (EAdd (EVar 39) (EVar 39))]
      [(10, EVar 41)] [(41%nat, 65537); (42%nat, 65537)]
      [ds_lookahead s; ds_strstart s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (18%bv : reg) as A18. symex_reg HR (11%bv : reg) as A11.
  unfold moreof. rewrite szwrap32_small in A18 by lia.
  split; [rewrite A18; f_equal; lia|]. split; [exact A11|]. fr_weak Hfr.
Qed.

Lemma h_slide : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) ->
  ws + (ws - 262) <= ds_strstart s ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x64)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
    /\ LREGS R /\ getr R 1 = zw (addr! (AddrP.f_fill_window + 0xa0))
    /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart s + ds_lookahead s - ws)
    /\ getr R 18 = zw (moreof s)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HW HK HL H10 Hsl. open_fw. open_wf HW. open_lregs HL.
  destruct HRI as (Hz & _). trim.
  cellS Hz dsl_strstart C172. cellS Hz dsl_window_size C104. rewrite Vwsz in C104.
  cellS Hz dsl_w_size C80. rewrite Vws in C80. cellS Hz dsl_window C96.
  run 30%nat [false] [RVal (EVar 42); RVal (EVar 39); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 34)]
      [(10, EVar 41)] [(41%nat, 65537); (42%nat, 65537)]
      [ds_lookahead s; ds_strstart s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (18%bv : reg) as A18.
  split; [exact A1|]. split; [exact A10|]. split; [exact A11|].
  unfold moreof. rewrite ?szwrap32_small in A12 by lia. rewrite ?szwrap32_small in A18 by lia.
  split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|].
  split; [rewrite A18; f_equal; lia|]. fr_weak Hfr.
Qed.

Lemma ret_ok_zw : forall z, 0 <= z < 2 ^ 64 -> z mod 2 = 0 -> ret_ok (zw z).
Proof using . intros z Hz H2. apply ret_ok_even. rewrite u_zw_small by lia. exact H2. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma CSTL_set_window : forall s w', CSTL s -> arr_len w' = 2 * ws -> CSTL (set_window s w').
Proof using . intros s w' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.

Lemma slide_copy : forall regs m s n,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 1 = zw (addr! (AddrP.f_fill_window + 0xa0)) -> getr regs 10 = zw W -> getr regs 11 = zw (W + ws) -> getr regs 12 = zw n ->
  0 <= n <= ws ->
  let w' := arr_blit (ds_window s) 0 (ds_window s) ws n in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0xa0)) : word) m' s6p_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w') /\ LREGS R
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg MEMCPY PV2 ROM_local.
  intros regs m s n HRI HW HK HL H1 H10 H11 H12 Hn w'. open_fw. open_wf HW.
  destruct HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  set (bs := fbytes (arr_get (ds_window s)) ws (Z.to_nat n)).
  assert (Hrd : rdn DPImg.psegs m (zw (W + ws)) (Z.to_nat n) = Some bs).
  { subst bs. apply (cells_rdn DPImg.psegs m W (2 * ws)); try lia. exact Hwin. }
  assert (Hlen : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  destruct (MEMCPY m regs W (W + ws) (Z.to_nat n) bs (zw (addr! (AddrP.f_fill_window + 0xa0))) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MW | lia | lia])
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 H10 H11 ltac:(rewrite Z2Nat.id by lia; exact H12))
    as (R & Hms & A10 & Hfr).
  symex_pc_lit_in Hms.
  exists R, (wbytes m (zw W) bs). split; [exact Hms|].
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_blit; exact Kwl).
  split; [|split; [apply CSTL_set_window; [unfold CSTL; tauto | exact Hl']
         |split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity] | exact Hfr]]].
  eapply (RI_updW m _ s w' 0 n HRI ltac:(unfold CSTL; tauto)).
  - replace (W + 0) with W by lia. replace (n - 0) with (Z.of_nat (length bs)) by lia.
    apply memcpy_agree_out; lia.
  - intros x Hx. apply wbytes_grows. exact Hx.
  - lia. - lia. - lia.
  - exact Hl'.
  - pose proof (cells_wbytes_bytes DPImg.psegs m W (2 * ws) (arr_get (ds_window s)) 0 bs Hwin
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
    replace (W + 0) with W in Hc by lia.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
    rewrite arr_get_blit. unfold arr_inb. rewrite Kwl, Hlen.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i (0 + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (0 + Z.max 0 n)),
      (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
    subst bs. rewrite fbytes_nth; [f_equal; lia | lia |].
    intros j Hj. apply (wf_wb _ _ _ HW). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition slide_fields (s1 : deflate_state) : deflate_state :=
  let s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws)) in
  let s3 := set_strstart s2 (ds_strstart s1 - ws) in
  let s4 := set_block_start s3 (ds_block_start s1 - ws) in
  if ds_strstart s1 - ws <? ds_insert s1 then set_insert s4 (ds_strstart s1 - ws) else s4.

(* [comment removed for export] *)
Local Ltac in_LF := unfold LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].

Local Ltac ri_field upd :=
  intros m s v HRI HK; pose proof HRI as (Hz & _); open_fw;
  eapply RI_updS; [ exact HRI | exact HK
    | apply upd; [exact (proj1 Hz) | lia | unfold dsl_SIZE; lia]
    | reflexivity | reflexivity | reflexivity | reflexivity
    | in_LF | lia | unfold dsl_SIZE; cbn; lia ].

Lemma RI_match_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) (set_match_start s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_match_start DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma RI_strstart : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_strstart DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma RI_lookahead : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_lookahead DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma RI_block_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_block_start DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma RI_ins_h : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_ins_h DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma RI_insert : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_insert DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma RI_high_water : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_high_water DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
(* 1.4: slide_hash ends with the store of slid.
                     (the slid landing, p17): slid is the layout's cell 59 and the model's slide_hash ends with
   `set_slid .. 1`, so the store updates the model state. STATEMENT CHANGE: `set_slid s v` here, and hx's post *)
Lemma RI_slid : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_slid DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)
Local Ltac cstl := intros; unfold CSTL in *; dsred; assumption.
Lemma CSTL_match_start : forall s v, CSTL s -> CSTL (set_match_start s v). Proof. cstl. Qed.
Lemma CSTL_strstart : forall s v, CSTL s -> CSTL (set_strstart s v). Proof using . cstl. Qed.
Lemma CSTL_lookahead : forall s v, CSTL s -> CSTL (set_lookahead s v). Proof using . cstl. Qed.
Lemma CSTL_block_start : forall s v, CSTL s -> CSTL (set_block_start s v). Proof. cstl. Qed.
Lemma CSTL_ins_h : forall s v, CSTL s -> CSTL (set_ins_h s v). Proof using . cstl. Qed.
Lemma CSTL_insert : forall s v, CSTL s -> CSTL (set_insert s v). Proof using . cstl. Qed.
Lemma CSTL_slid : forall s v, CSTL s -> CSTL (set_slid s v). Proof using . intros s v H. exact H. Qed.
(* [comment removed for export] *)

Lemma CSTL_set_head : forall s h', CSTL s -> arr_len h' = hs -> CSTL (set_head s h').
Proof using . intros s h' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.
Lemma CSTL_set_prev : forall s pv', CSTL s -> arr_len pv' = ws -> CSTL (set_prev s pv').
Proof using . intros s pv' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sl2 : forall regs m s1,
  RI m s1 -> CSTL s1 -> LREGS regs ->
  0 <= ds_match_start s1 < 2 ^ 32 -> ws <= ds_strstart s1 <= 2 * ws -> 0 <= ds_insert s1 <= ds_strstart s1 ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0xa0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x100)) : word) m' s6p_rom)
    /\ RI m' (slide_fields s1) /\ CSTL (slide_fields s1) /\ LREGS R
    /\ getr R 12 = zw (HD + 2 * hs + -2) /\ getr R 13 = zw (HD + -2) /\ getr R 10 = zw ws
    /\ getr R 11 = zw (ds_strstart s1 - ws)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s1 HRI HK HL Hmsr Hstr Hins. open_fw. open_lregs HL.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HRI as (Hz & _ & _ & MS & _).
  cellS Hz dsl_match_start C176. cellS Hz dsl_block_start C152. cellS Hz dsl_strstart C172.
  cellS Hz dsl_insert C5932. cellS Hz dsl_hash_size C132. cellS Hz dsl_head C120. cellS Hz dsl_w_size C80.
  rewrite Khs in C132. rewrite Kws in C80.
  unfold slide_fields.
  set (s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws))).
  set (s3 := set_strstart s2 (ds_strstart s1 - ws)).
  set (s4 := set_block_start s3 (ds_block_start s1 - ws)).
  assert (E1 : Z_to_le_bytes 4 (szwrap 32 (ds_match_start s1 - ws)) = Z_to_le_bytes 4 (wrap32 (ds_match_start s1 - ws))).
  { apply Z_to_le_bytes_eqm. rewrite wrap32_mod. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32).
    rewrite szwrap_eqm, Z.mod_mod by lia. reflexivity. }
  assert (E2 : Z_to_le_bytes 8 (ds_block_start s1 mod 2 ^ 64 - ws) = Z_to_le_bytes 8 (ds_block_start s1 - ws)).
  { apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Zminus_mod_idemp_l. reflexivity. }
  (* [comment removed for export] *)
  pose proof (RI_block_start m s1 (ds_block_start s1 - ws) HRI HK) as Rb.
  pose proof (CSTL_block_start s1 (ds_block_start s1 - ws) HK) as Kb.
  pose proof (RI_strstart _ _ (ds_strstart s1 - ws) Rb Kb) as Rbs.
  pose proof (CSTL_strstart _ (ds_strstart s1 - ws) Kb) as Kbs.
  pose proof (RI_match_start _ _ (wrap32 (ds_match_start s1 - ws)) Rbs Kbs) as R4.
  pose proof (CSTL_match_start _ (wrap32 (ds_match_start s1 - ws)) Kbs) as K4.
  assert (E4 : set_match_start (set_strstart (set_block_start s1 (ds_block_start s1 - ws)) (ds_strstart s1 - ws))
                 (wrap32 (ds_match_start s1 - ws)) = s4) by reflexivity.
  rewrite E4 in R4, K4. clear Rb Kb Rbs Kbs E4.
  trim.
  destruct (Z.ltb_spec (ds_strstart s1 - ws) (ds_insert s1)) as [Lt|Ge].
  - pose proof (RI_insert _ s4 (ds_strstart s1 - ws) R4 K4) as R5.
    pose proof (CSTL_insert s4 (ds_strstart s1 - ws) K4) as K5.
    run 40%nat [false]
      [RVal (EVar 43); RVal (EVar 42); RVal (EVar 44); RVal (EVar 45); RVal (EVar 40); RVal (EVar 36); RVal (EVar 39)]
      NoPins [(41%nat, 1); (42%nat, 65537); (43%nat, 2 ^ 32); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [0; ds_strstart s1; ds_match_start s1; ds_block_start s1 mod 2 ^ 64; ds_insert s1]
      (fam (ds_window s1) (ds_head s1) (ds_prev s1) (cs_input (ds_strm s1))).
    rewrite E1, E2, (szwrap32_small (ds_strstart s1 - ws)) in Hms by lia.
    eexists R, _. split; [exact Hms|].
    split; [exact R5|]. split; [exact K5|].
    split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
    symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (10%bv : reg) as A10.
    symex_reg HR (11%bv : reg) as A11.
    split; [rewrite A12; change (2 ^ 1) with 2; f_equal; lia|]. split; [rewrite A13, shl32_shr31 by lia; change (2 ^ 1) with 2; f_equal; lia|]. split; [exact A10|].
    split; [rewrite A11, szwrap32_small by lia; reflexivity|]. fr_weak Hfr.
  - run 40%nat [true]
      [RVal (EVar 43); RVal (EVar 42); RVal (EVar 44); RVal (EVar 45); RVal (EVar 40); RVal (EVar 36); RVal (EVar 39)]
      NoPins [(41%nat, 1); (42%nat, 65537); (43%nat, 2 ^ 32); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [0; ds_strstart s1; ds_match_start s1; ds_block_start s1 mod 2 ^ 64; ds_insert s1]
      (fam (ds_window s1) (ds_head s1) (ds_prev s1) (cs_input (ds_strm s1))).
    rewrite E1, E2, (szwrap32_small (ds_strstart s1 - ws)) in Hms by lia.
    eexists R, _. split; [exact Hms|].
    split; [exact R4|]. split; [exact K4|].
    split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
    symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (10%bv : reg) as A10.
    symex_reg HR (11%bv : reg) as A11.
    split; [rewrite A12; change (2 ^ 1) with 2; f_equal; lia|]. split; [rewrite A13, shl32_shr31 by lia; change (2 ^ 1) with 2; f_equal; lia|]. split; [exact A10|].
    split; [rewrite A11, szwrap32_small by lia; reflexivity|]. fr_weak Hfr.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sl3 : forall regs m s,
  RI m s -> CSTL s -> LREGS regs -> getr regs 10 = zw ws ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x120)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x148)) : word) m s6p_rom)
    /\ LREGS R /\ getr R 12 = zw (PV + 2 * ws + -2) /\ getr R 13 = zw (PV + -2) /\ getr R 10 = zw ws
    /\ (forall r : reg, reg_in r [12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HK HL H10. open_fw. open_lregs HL.
  pose proof HRI as (Hz & _). cellS Hz dsl_prev C112. trim.
  run 20%nat NoDirs [RVal (EVar 35)] [(10, EVar 39)] NoBounds (@nil Z)
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A12; change (2 ^ 1) with 2; f_equal; lia|].
  split; [rewrite A13, shl32_shr31 by lia; change (2 ^ 1) with 2; f_equal; lia|]. split; [exact A10|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hx : forall regs m (s : deflate_state) more,
  RI m s -> CSTL s ->
  LREGS regs -> getr regs 18 = zw more -> 0 <= more <= 2 * ws ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x168)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x170)) : word) m' s6p_rom)
    /\ RI m' (set_slid s 1) /\ LREGS R /\ getr R 18 = zw (ws + more)
    /\ (forall r : reg, reg_in r [18]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s more HRI HK HL H18 Hm. open_fw. open_lregs HL.
  pose proof HRI as (Hz & _ & _ & MS & _).
  pose proof (RI_slid m s 1 HRI HK) as Rs.
  trim.
  run 5%nat NoDirs NoReads [(18, EVar 41)] [(41%nat, 2 ^ 17)] [more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|]. split; [exact Rs|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (18%bv : reg) as A18. rewrite ?szwrap32_small in A18 by lia.
  split; [rewrite A18; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition slide_clob : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 28; 29; 30; 31]%bv.

Lemma slide_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) ->
  ws + (ws - 262) <= ds_strstart s ->
  let n := ds_strstart s + ds_lookahead s - ws in
  let s5 := slide_fields (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x64)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x170)) : word) m' s6p_rom)
    /\ RI m' (slide_hash s5) /\ CSTL (slide_hash s5) /\ LREGS R
    /\ getr R 18 = zw (ws + moreof s) /\ getr R 11 = zw (ds_strstart (slide_hash s5))
    /\ (forall r : reg, reg_in r slide_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg MEMCPY PV2 ROM_local.
  intros regs m s HRI HW HK HL H10 Hsl n s5. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  (* [comment removed for export] *)
  destruct (h_slide regs m s HRI HW HK HL H10 Hsl) as (R1 & Hms1 & HL1 & A1 & A10 & A11 & A12 & A18 & Hfr1).
  (* [comment removed for export] *)
  destruct (slide_copy R1 m s n HRI HW HK HL1 A1 A10 A11 A12 ltac:(lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & Hfr2).
  set (s1 := set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in *.
  (* [comment removed for export] *)
  destruct (sl2 R2 m2 s1 HRI2 HK2 HL2 ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia))
    as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & B12 & B13 & B10 & B11 & Hfr3).
  fold s5 in HRI3, HK3.
  (* [comment removed for export] *)
  pose proof HRI3 as (Hz3 & _ & _ & _ & _ & _ & MH3 & _).
  destruct Hz3 as (_ & _ & _ & Hh3 & _). unfold dsl_headA in Hh3.
  pose proof HK3 as (_ & _ & Khl3 & _). rewrite Khl3 in Hh3.
  assert (Hhb : forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s5) i < 65536).
  { intros i Hi. replace (ds_head s5) with (ds_head s). apply (wf_hb _ _ _ HW). exact Hi.
    subst s5 s1. unfold slide_fields. destruct (_ <? _); reflexivity. }
  destruct (hl_loop ((waddr! (AddrP.f_fill_window + 0x100)) : word) ((waddr! (AddrP.f_fill_window + 0x120)) : word) HD ltac:(lia) ltac:(left; split; reflexivity)
              (Z.to_nat hs) R3 m3 (arr_get (ds_head s5)) hs hs ltac:(lia) ltac:(lia) ltac:(lia) Hh3 Hhb MH3 B12 B13 B10)
    as (R4 & m4 & Hms4 & Hc4 & Hag4 & Hgr4 & Hfr4).
  set (h' := slide_hash_loop (Z.to_nat hs) (ds_head s5) hs ws).
  assert (Hlh' : arr_len h' = hs) by (subst h'; rewrite slide_hash_loop_len; exact Khl3).
  assert (HRI4 : RI m4 (set_head s5 h')).
  { eapply (RI_updHD m3 m4 s5 h' HRI3 HK3 Hag4 Hgr4 Hlh').
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc4). intros i Hi. cbn beta. subst h'.
    rewrite (slide_hash_loop_get (Z.to_nat hs) (ds_head s5) ws i hs) by lia.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i hs); cbn [andb]; try lia.
    apply shv_shm. apply Hhb. lia. }
  pose proof (CSTL_set_head s5 h' HK3 Hlh') as HK4.
  pose proof (LREGS_via _ _ _ HL3 Hfr4 eq_refl) as HL4.
  (* [comment removed for export] *)
  destruct (sl3 R4 m4 (set_head s5 h') HRI4 HK4 HL4 ltac:(rewrite (Hfr4 10%bv eq_refl); exact B10))
    as (R5 & Hms5 & HL5 & C12 & C13 & C10 & Hfr5).
  (* [comment removed for export] *)
  pose proof HRI4 as (Hz4 & _ & _ & _ & _ & MP4 & _).
  destruct Hz4 as (_ & _ & Hp4 & _). unfold dsl_prevA in Hp4. cbn [ds_prev set_head] in Hp4.
  pose proof HK3 as (_ & Kpl3 & _). rewrite Kpl3 in Hp4.
  assert (Hpb : forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s5) i < 65536).
  { intros i Hi. replace (ds_prev s5) with (ds_prev s). apply (wf_pb _ _ _ HW). exact Hi.
    subst s5 s1. unfold slide_fields. destruct (_ <? _); reflexivity. }
  destruct (hl_loop ((waddr! (AddrP.f_fill_window + 0x148)) : word) ((waddr! (AddrP.f_fill_window + 0x168)) : word) PV ltac:(lia) ltac:(right; split; reflexivity)
              (Z.to_nat ws) R5 m4 (arr_get (ds_prev s5)) ws ws ltac:(lia) ltac:(lia) ltac:(lia) Hp4 Hpb MP4 C12 C13 C10)
    as (R6 & m6 & Hms6 & Hc6 & Hag6 & Hgr6 & Hfr6).
  set (pv' := slide_hash_loop (Z.to_nat ws) (ds_prev s5) ws ws).
  assert (Hlp' : arr_len pv' = ws) by (subst pv'; rewrite slide_hash_loop_len; exact Kpl3).
  assert (HRI6 : RI m6 (set_prev (set_head s5 h') pv')).
  { eapply (RI_updPV m4 m6 (set_head s5 h') pv' HRI4 HK4 Hag6 Hgr6 Hlp').
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc6). intros i Hi. cbn beta. subst pv'.
    rewrite (slide_hash_loop_get (Z.to_nat ws) (ds_prev s5) ws i ws) by lia.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i ws); cbn [andb]; try lia.
    apply shv_shm. apply Hpb. lia. }
  pose proof (LREGS_via _ _ _ HL5 Hfr6 eq_refl) as HL6.
  (* [comment removed for export] *)
  pose proof (CSTL_set_prev (set_head s5 h') pv' HK4 Hlp') as HK6.
  destruct (hx R6 m6 (set_prev (set_head s5 h') pv') (moreof s) HRI6 HK6 HL6
              ltac:(rewrite (Hfr6 18%bv eq_refl), (Hfr5 18%bv eq_refl), (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact A18)
              ltac:(unfold moreof; lia))
    as (R7 & m7 & Hms7 & HRI7 & HL7 & D18 & Hfr7).
  exists R7, m7.
  split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
    eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|]. eapply msteps_trans; [exact Hms6 | exact Hms7]. }
  assert (Es : slide_hash s5 = set_slid (set_prev (set_head s5 h') pv') 1).
  { unfold slide_hash. subst h' pv'.
    replace (ds_w_size s5) with ws by (symmetry; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HK3))))))).
    replace (ds_hash_size s5) with hs by (symmetry; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HK3))))))).
    reflexivity. }
  rewrite Es. split; [exact HRI7|]. split; [apply CSTL_slid; apply CSTL_set_prev; [exact HK4 | exact Hlp']|].
  split; [exact HL7|].
  split; [exact D18|].
  split.
  { rewrite (Hfr7 11%bv eq_refl), (Hfr6 11%bv eq_refl), (Hfr5 11%bv eq_refl), (Hfr4 11%bv eq_refl), B11. f_equal.
    subst s5 s1. unfold slide_fields. dsred. destruct (_ <? _); dsred; reflexivity. }
  intros r Hr.
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
