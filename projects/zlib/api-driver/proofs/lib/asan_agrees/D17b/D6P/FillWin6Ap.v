(*                   (zlib 1.4): the P twin of flush's 1.4               (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWin6Ap () := KReplay.lz_vm "#%5YC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E16MemRel5cellsC:!siT4D17b2DP5DPImg5psegs!w@>Z!vN/!u^23nat!sEC1!vD25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!ta@1!s`>t!sB<3pow!w:`6mapped!t/=mul!ue82eq00C8!tIT8PropExec4getrK!zQD1K!tL74True01C!se@4BvWf!v<Y:SymEx2Expr2zw!v<=add!xD@3!{4V8ZlibSpec6zmodel<DeflateState9ds_w_size!uOZFillWinMem5fp_sp!smd4fp_S!slY8DSLayout8dsl_SIZE!t\hW!t\cp_wind!|h[!w%2PV!t]b6p_prev!t[hHD!t[ehead!{=s<ds_hash!{@i7fp_strm!ube!sl^Z!yd'z!{Bk5fp_IN!t]b5zp_in!x-f6ZIface7arr_len!y$s8cs_input!t#s7ds!xE%!s~f!wb'!v-$wf_wsr!xThwf!tlwhsr!s}s5wf_ni!wis:cs_next!zgi!u#4a!u#t;cs_avail!u$v8wf_inlen!#?l<sub!sC<>pow_pos_nonnegI!#B+<!#F:<:pow!sf&!#G@;4list01I4!sj&9micromega:ZM!s1';!t#%!v4$!#K3=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#NJ<!v>%1K!#QiB2!t3E4!t}I5!x9<8B!v;&!sH6!{f-CZ!sT$Checker_soundK!#Mt:1!y0=bool00K!sFA1!tZA=!tZ0C!{x<4findC!ts78eq_ind_r!#3?;6modulo!sF<9mod_small!#?wqget!sxm8arr_ini!syn<!ts&!s}k;LmatchModel2pb!#?kX!#Ui%<cell_read_at!|JE!}zF5!|mI!#3^E7!zG86!zG%!ul`4cell!{/=of_nat!#XX9x!#XX`3rdn!#4tC1!#bU:?!s<26BvBase=bytes_le_to_ZI!tmU6CatSim6msteps!#[2amks!{MW4D17b3D6P6Segs6p7s6p_rom!#AA<eqb!twV7CatExec6w!vT$!w1SZ_to_le_!sc%<!u]]!#I}&6Ap3FXG4Walk3sh!#URY9!#][$Tac6reg_in!#CCA2!#9GA2!w=<4lan!#az=lt!#4@Y!#_m,6szwrap!}89or!#F<=8eqb_spec!#<>;7reflect!#<A-5Lists7ListDef6Forall02I!#3jX!u>%8sidecond!#jG[!sn'c_denot!y-c3mkEC!v4;3app!z7dNoVals!#Rsc3fam!#Nsr9ds!#`v_!ve-F0'K!y/i5K!|7c4e!#=+$!sni2!snj9!snj>!w-j1K!#wl?5Instr;branch_!sX$!v$k;!snj!#s7<7add_0_r!#6rc2!#rw==mod_pos_b!#L3$!#K1>!#UM/3!#D;C5Psatz!#Nv7!s{;2!s{K6!s{N1!s{K4!#F7=3Pol!spM5!sOK7!#:HB1!#9X_9scs!#9Yh=!t^%_of_rev!#RK73and!t~[!t7,7pins_ok!#S<<prod00I!}5i!#T+=!t6$!#Z6F3!}Xev!#DJc8vb_goals!vW<3nat00!#Q\q8wb_range!#R\rwb!txsp!tx'!wtc3vf!{Md8f!wu&!|>drg!so$!#FP_6region00K!slg!#4b`7flat_ok!#FO<s!#Uz[!tv&sok!t/@fst!#PJJ>Riscv!sE+8store_ok!#W%<to_na!#76c>symex_!t=+!#4T4;ZifyClasses;rew_iff_rev!#N92Peano2le!#iX7!sk/5mkre!#YR34Znat5Nat2Z6inj_le!$1D@;bv_unsigned!t?B7!u+&!sMB9and_morph!sOB6eq!su%!#:[58!v<%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!w8E!#N{e8!#3$%!#3qc;!z2&ound!#XmsfwC!tnc4RVal!#4p_9sym_state01!#IVi6!snj=!snj<!snj4!#9g`sentry!#9gb!sl&1I!xcj!#Zn`3run!|rd!uH$!t]%!#:?;6length!$HR=N00!#7,@5bv_eq!#=?`regs_ok!#<za_reg!#A<dchanged!sndsr_pins!uJ`5sr_i!#@1ainv!vyc4s_pc!sh`9mem!#PM^!v-+_log!#{g9x01!#z4;tra!wQb6s!#y;$3!{r%7tactics<f_equal_hel!#<Nc:!#k\$_sub!u@83not!#PTE7!#j275False00!#<^r<slide_val_eqI!#eiq=d!s3%!#6T'!u3r2RI!sys4CSTL!s{s5LREGS!#igr>ds_match_star!$AOs;!$AO$!t&x9ds_insert!{6zfields!u,s7ds!$N:$!s~v!$M]i!$,g%3arr!ttwwra!$Uyd3zs!xft3FRM!#8pY!$+_$9!s7$_ou!tit2LF!thY!$Q0'?dsl!~I0!#8p7proj1!t8b;dsl_scalars!sqg!#w7$A!sqb9dsl!}/$!sohhead!so[!$S=&;z!vFd!sq'9zsl!$R9%!y<fblock!#8_x>ds!t,0!t|a<!z$$!#9V&!sra:d!va$se!spd=!y7$!$\h`!$cM0head!uUg!$fd%!xBr?set!#?'q!#9x%6wrap32!u#s<set!#?}{!v+$!{Id!#;0,A!$8Y/_eq!$:I<7mod_mo!yBZ!#Z5,:!$5p$!t;$!x<l:!x<%!to$4!#fw2divBZminus_mod_idemp_l!#<5r>RI!wb0!t,r@CSTL!t/~k;RI!zw,!t&r=!u3$!t+{>RI!#3&/!w@x!t//!$=Q;lt!$=QA8BoolSpec!#{#g!$bd0set!#K{y9RI!t$z;!vz$!t&%!$59S6!#GwYSymAux>!#46$32!$U$%!#c'+!#o<%?Relation!#tK+flexivity!sTEBPreOrder_R!s]&e!yN<;le_preorder!yQ<:comparison!$+<=!sL/!#r\69SatDivModCZ_mod!$dV%!$d]&!#8'b!#k:$:!z?tLREGS_via!$I+<divC;!tEl;shl32_shr31".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Notation zstR := (zst DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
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
  ltac2:(KReplay.run1z (kr_t_FillWin6Ap ()) [] "#+_pp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR$O1S17O1S18O1S19O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&7!s_%?O1pB1!td%3nS1@Q1@!s7%Q!s2$g004Lg005OS1Af3p,1Bg006VS1B!tP,S1Cg0074S1DQ1Dg007SS1E!s@%Ff0f2O7!sq%82S1Gg008MS1Hg008iS1If0O2S1Jg009GS1K!sV$2O2Q1GQ1HQ1If5f1O1O2Q1K!s1%Q!tJ&!s%>:!tK%LO1S1M!vC%!vI'NO1S1OO1S1PO2O2!uc%i201ipB1120Q1Kf2g009cS1QQ1C!t<$1!s%-!ui&RO1S1SO1S1TO1S1UO2S1VO2g00:@f6!vG&;DS1WQ1Cf3O2O3g00;aS1X!wU%<;S1Yf8g00=<S1ZQ15!uO-!t6,[O1S1\O1S1]g00=_S1^g00>;S1_!sY$]O2dO3S1`!tJ$>^S1ag00?bS1bQ1bp,1BQ!tQ%5O2S1c!sL$@?S1d!x-/eO2O1O3Q!tj$Q1Yf9Q!t`,1Q1[!sM%fQ1^Q!tF&f!tF$O2Q1a!t6+eO2S1gO1S1h!ss/:Q!uU04!ss%i!ss-i!ss,g00@]S1jp,2ds!sP%kO3!x|'B!u%$f8O2Q1Hf8f7O2!uH$B7Q1A!y/11!s+1!s%22Q!vs%l!y41m!s5/!s9%n!s}7!s/%mO1S1o!sW3p!tV:!sO4q!sO1!tY+S1rp,3memp,1Sp,2spp,1pp,2zp!v4$p,3HFWO<!v3'r!sJ$!v1$!s0$Q!zw0!z]$sO1S1tO2S1u!vP&C>!vP$nQ1pQ1qQ!tARIp,1S!t@$!xk%Sg00DDO2Q!t-+EL!t-\KQ1Ig00FRS1vp,1p!~\%HQ1bQ!s7'!{:%Q!y=,2S1w!tM/GZ!uU`g00HaS1x!tM3!s7&Q!t;1Ig!t;cJnS1y!t;3y!ub/g00L4S1z!ug+!tO/MQ!tOcNZS1{!tO3!s7&g00O`!t=/Ph!t=cQoS1|!sI$!#8%%!t>$!s8'g00S4!#9%$TFg00U_S1}!~o-~O2S20!t`/W7!xz,Q!vC+!s,$g00XN!t~WS21O4!#4#,MO1S22!z2023!sC$!tH,BQ1NO1S24O2S25!ti$YU!ti<Q!t023!sH/!wM&!s5'Q!#:N$g00Zl!swC!w'&\BQ!vU/26!se$]]!t^IIg00_3!sh17!wr%27!#3i,9O1S28O2S29!to&`O!toFbQ26Q!sw$20O2fBg00ahS2:fE!v%'O2S2;g00bES2<!t<$tO2S2=!#3#$Q1CO2S2>!tz%!sB$!s?'u!#=m&!s+%S2?!sK'!sY$@g00bmS2Ag00cIS2B!t&%f1O3pB0000i212HapB0121S2CQ2@Q2A!si'!t'/!sF$DQ1^i226__sat3pB2122i23!s6%4!s6$3S2E!si$!#B1%cmS2Fg00dMS2G!{U$e9S2HQ!s3'YS2I!sP%f7S2JQ1@f2O2S2Kf1g00fUS2LQ1@O1O4S2Mg00g3S2N!s8$g00gQS2Og00h5S2P!s;'h`S2Qg00i?S2RQ2Rg00i_S2Sg00j?S2TQ!sQ&Q2QQ!sG$Q!sB%cS2U!sB:kGS2V!tt%l2S2W!uT$!x$,Xg00lUS2Yg00m<S2Z!sF$3O2S2[O4g00m_S2\O7S2]Q!t29Q!t,$Q2[Q2YQ!sf&2!t-+^O4Q!sf%_O7g00n?S2`Q2RO1Q!uE9!t4B!u6%IO2S2aQ!u+$naS2b!tP'XO3S2c!tB+d!stBcg00oDS2eQ!tw+O7O8g00ok!s^,SO2S2fg010Mf0f2g011?S2gg011YS2hg0129S2iO2S2jQ1XQ!s9%Y!#GI$Q2iO3dg013E!u1%f1O3O4S2ki244__ff!z:$4i258__varmap!s8$5i265__wit!s5$6i274__x1!{W$7i284__x2!s4$8S2l!zt%!#B_10O2S2mQ1Hf0f1!#H}/Q2:f1!xw/nO2S2oQ1KQ2n!#IQ$!|N-7!s+$8S2pf0fFfGf>O3i297__arith!to$9i2:;liafast_de!u;%:!tA-fFQ2;O1S2q!#4M%q!#6''13dS2rQ1@fGQ2:fF!tg/sO1S2t!uR$X!{-$14BS2uf0!sd$fHQ2:fG!sW/vO1S2wO3i2;1z!v>$;g014bS2xQ2tQ1PQ!~E+2F!~'$Q!~3&Q!}{%!sl$yQ!}b&Q2O!yY9!z}Wa!|3$[!z_+z!|cEe!{['PO2!zb+S2{Q!|V+{O8Q2fQ2k!y`%!yT%!yK%!yC%S2|!y2'JQ1K!vY&O2S2}!wd,!ul$~Q1Kf!#:c&!xo/S30f0f!yM$H!w3-31O1S32f!sT$2129!xd&3g015E!wu%6WS33Q1@fEfGO3S34Q2s!sG$7j!s<&Q2sO4O6!xO+9AS35Q!sO%2Q2tO3S36eQ36g01:SQ1AfI!#MK,2v!#;,,!te&7!uU$38Q1FQ2wQ35Q!tQ%FfHO3Q2vO2S39!xv,!xy7M!xo,!wi>g01;]S3:!wt%g01<@S3;!#4Y,CO2S3<Q!#4Q%^!#4Q$3=O3O3S3>g01<cS3?Q!sh'Q!sc%3=g01=JS3!tj$3<Q10!uR%3S3A!sb%B!x{&!xiA!~~%!uZ&!v~$Q1bf0!#Hg%2n!vF%C!s;+2nQ!v['DO3!~[/f0fIp,1B!xX1!sz+!#Qy+!v}$O2Q38!xT$=mS!#5Q%!sJ/3!#4=%@g01>IQ1Af!zU$FfJQ2:fI!x:/FO1S3GO5!~%%fFQ31!x$&2lQ2pf0fIfJfAO3!z@02!t>-31!uK+Hf0O6i2<1H!sN$<Q2r!w?$w!v>+f0Q2uQ32!yk'W!tZ$7O1g01?KS3IQ1!t`$JO2!s$$3!tf%!so5Q32f0!sE,g!sE%O2Q2u!sM$PO2Q2x!s1%!uG'|Q30f0Q3Gf3!|`3O6Q39f0O6O8g01?kS3KQ2HQ1?O1S3LQ3L!~%$XQ1>Q3LO1S3Mg01@ES3NQ1AfJQ1aQ3HO1Q1FO4g01AEQ3Lf0O2S3O!#U\%@g01AgS3Pf0O1!|B,GfIO3!ww%3O2i2=2bs!uK$=O2!|QgQ3BQ!{h+!{n3<Q2^O3O3!|]'eO2S3QO3!{c[3DQ1b!{i-!#;]&e!x8%!{U0J!{U<3!#N7$!#ZV-H!sn-!xz&!sI3I!sI+!t^'<Q1YfM!#Yn&]Q1^O3S3RO2Q1af0O1!yT'fC!{4/F!{4+Sf0!#65%!sp$LQ!sb&Q3SO1O3!wd~!wd$2^Q3<!wd$!wYlf1Q1C!wY=L!#40E2:fJ!#3F+!vJ&!wS0fJ!t31Q!#4O22:fK!#41-T!sl+@Q3KQ1=!s%$Gg01BdS3UQ1Ag01CgS3Vp,2fxfPp,2PCfOg01DhS3WO5S3XQ!sD'0Q2hQ1<g01F3S3YQ2:fM!t</ZQ1IO2p,3PCX!so$n010!s#$20000S3[g01FPS3\fOQ1af1O1g01GRS3]Q1Fg01HOS3^fNQ3ZO1S3_O!}q$Q3WO5!#`1%!yG'0!yG$S3`!#aU$!#7I1Z!vA,1O3Q16Q15O1S3a!#Fc'IcS3bf0g01JjS3cQ3aQ3RQ!s/%!#b'/RO1S3dO1S3e!{K$!sJ4SO1S3f!sB%2FQ3aO1S3gO3!#;2$hO2g01KJS3iO3S3j!u8,2f!vQ$kQ1YfR!~'$3!#gR&>1r!yN$>O2S3lO2i2?1R!z>$?O!#G^$;!xg%g01KjS3mQ1b!w`$@g01LHS3nfLQ3TO1S3oQ2ug01LeS3pQ28Q2:Q3o!#Va-O2S3q!#?m,:O1S3rO2S3s!vc%!#V5&I!x:1Q1d!zf+q!yv4Q!yq$Q!yQ03[Q!xf&!~q/Z!z_&O1S3tQ!xv$f!xd03l!uj&!ur2!#85+JfLO3Q3TO2S3u!tWN!t>'Q!v_-Q3nf1Q2uQ!vM'f1!vL3vQ!v9Nv!#<X$!uC>!#6p$3oQ1@Q2}!#64%5Q3uf4O6!#Ld+3uO2Q1KQ3u!#Fb&,3HPCg01MmS3w!|'+!},$!z]$;!{%'2!#hh31!s>33d!#gB'3x!s,%y!#gt0O1S3z!#85%{O3S3|!t>'3PCX!t?=!s2$!ss7}!ss&~O3S40O2S41!u;E2!s%11Q!t|%O1S42!t/243!t/%44O3S45!t|C!s/'!sn56!sn&7O3S48O2S49O2Q3wQ41Q49!z'7!z$&R!#6J$Q!xk$!#6B2Q!#6=$O!#6=,4:!#6=@Q3\fQ!|M14:!|M+!{28!|3,NfPO3Q4:O2S4;!{G/Q4;!{H24<!{HN4<!{H1!#7K'!#7A84:!#7A03aQ!#5k'!#5b$T!#5b-!#5]&!|D,f0Q!y?%3|Q40!wD>T!wD%S!wD?Q!wD/=!wDES!wD2=!wDKPfRO3Q4=O2S4>!wD1>!wD3?!wDO?!wDQ=!wDCV!wDAS4@f0Q3|Q2r!sZ${!s+$!#4++f0Q3{O3Q40O2!s;/44O3Q48!uW%A!x#AYf3fX!w|?V!w|/B!#_:$4C!x#%f3!w|5X!w|2B!w|KUfWO3Q4BO2S4D!w|1D!w|3E!w|OE!w|QB!w|C[!w|CF!#?A&@3HPC!sH$@i2A2PC!sJ$A!x2/Q3{!x3$S4G!x61Q3{!x7$S4H!x:&Q40!xx'~!xx,4!x{-~O3S4I!sk%4H!x~,7O3S4J!sj$!xx=ZQ3{fY!xy?W!xy/K!xy&Lf2Q3{!xv5Y!xv2K!xvKVfXO3Q4KO2S4M!xv1M!xv3N!xvON!xv%S4O!xyKK!xyC\!xy7S4P!#?^-!xl%B3PCX!s;$B!x#2Q3~!x$$!w}1Q3~!w~$O!#d#$NGQ2:fU!wG/Q!wG&Rg01NiS4S!s_$@Q!s?%3Q3Y!s1&!vH$TQ4CQ2hQ!sM,!x/$3S4U!y&>]Q3{f\!y&8f2!u/$!xh6\!xh12:fZ!u-/V!xwKYf[O3S4WQ4VO2S4X!xz1X!xz3Y!xzOY!xz'Z!xzKV!xzC_!xz9[!#<<,1!wB&2:fX!v1,!wN&\g01OLS4]g01OmS4^g01Q5S4_Q1Af[g01R;S4`f\g01S?S4a!vM$cQ1@!tt$!s0$Q2:fY!w2/b!s>&!#wg+2FQ1@O1O3S4cO3O3g01S\S4d!s0$TcS4eg01UhS4f!sX'!wS%XfZO3S4gQ4gQ1~O4g01WBS4hO4S4iO3S4jg01XFg01YNS4kg01ZVS4lQ1D!s%|FO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<g01[^Q!uv%!s9%=O1S5>!wc,O2S5?Q1I!#T9$\f!uI$EO1Q5>O2S5@O4S5AQ3cQ!xw$]nS5BQ3ig01_6S5Cg01_hS5DQ3rQ4kQ5?g01a0S5EQ1eO1S5FO2S5GO2S5HQ!sL,<Q!s?%IO2S5JO4S5KQ2FQ4^!y#$5L!#]#'!#7\'b!#\2&5M!#OR%!#az-3MQ!#am$]!#V^%Q1FO4Q!#a`+Q!#a[%4eQ!yg3Zf\O3S5NQ5NQ1~!ut+2:f[!{$-5OO6O3!|Q&=!#O,&fAQ1bQ5MQ1IO2g01b8S5PQ5MO1O6!tr<!#4E%g01bYS5QQ4`f]Q!|U94VQ!|+%Q4dO3!u414WQ4W!{i$Q!{d$5RQ5?!}{%2!uw=5QQ5RQ5@O2!uD/eQ!~<&Q4iQ5AO4eS5SQ4]Q4^Q4jQ!wd,g01c]S5T!#4E04b!#]6-S5UQ3sQ1^Q2A!#`T4!$#I$!#`YH2aQ2eQ!#mj+;O3S5V!#`FA!$'5%3sO2f0!#__$i2C7!#x8%!s7$CS5WO3S5XQ!#So'2uQ!u,$O2S5YO2Q1KQ5!#7o&S5ZQ5TQ1gQ3sQ!s`%[!s`0!s@$O2S5\!s`&\!s`+]!#e265O!vN1^Q!#l;,5!zM$_!#U~/1g!sH+!sp12:f\!zd/`!t#/f0O3S5a!sp'!#e2,3cQ2Gg01dDS5bg01e0S5!#7F$EO2S5dg01eYS5eg01fES5fQ1@Q5dQ!sJ&!}q$gO3g01fnS5h!t?$!sy$Q5b!sN$eQ!sZ'g01gZS5i!#]<$hCS5j!sj$!#;H'5g!{F$!sl&!yE&!#j`$!#fw5O!#zbT3=Q3?Q2a!#zb&5k!#z$+!s^@!#lN7=!#gh-S5lQ!#ub/!s:$m!t8+n!#{/B!s+$!#h+02n!#<u$5o!x^/f1!x\&2!#=E-!xY,!sI&!yd$p!#>:/!#hZ+]p,1Bf4!#s~0Q5\Q2x!{B&!$#N<!$#Dw3<!$#D05q!$#DF!#yY/s!yB$!sf'rO7S5sQ!$1#_aQ2YQ!x2+!sSA5mQ2eQ!#4@'O7!x^C!x>$!#3?$Cf0O2S5t!$$n%uO2S5uO!$-o,5p!#3S%p!#3S%!xC/f0p,1Bp,2H!#mt1O3S5vO6Q2uQ5^!#4D%wQ2x!s4%!~c5!}b-i!s+$!}U%!y_$x!~O&4mO2S5yO3!sP'gQ5dO3S5z!}o&!sq2g01hdS5{!s1%iM!sx$CO2S5|Q5yO3S5}!sp'!#3W$!#<a$O2S5~!t$%60O3S61!t'%!~r+S62O3S6!~xO!~K/!sH:!yFhl!yFIl!yF4S64!#3'O5o!yW,1O2S65!$/$%uO2S66O2S67!yZ,!#3B$2!#3B%3!#8x,68!#9y/69!z'%69!z'3!#3N;!z;%4!z;1O6i2D2H!#<f$D!s+$<!#5/&u!#Ab&eO2!t4$!#;1$6:e!sH&5QQ4iQ5HO2!s1'JO!x`$;!#@-0KO4eg01j6!#@,$O2S6<O6O6g01jWS6=!sP+3cQ4^Q5AQ5LO3O4S6>eS6?Q6>g01k^S6@!sg$!t$$\Q5RO3S6!#Fh%Q5K!sd,!#Ep+6BO3S6Cf0O4Q!t6%\Q5RQ6CO4S6DeS6EQ6Dg01llS6F!#NS%1Yf^!#te$6G!#QG05O!#Q8'!#u>1^!#sp&!#sh$O2S6HQ1hO3S6I!sO9i!sO+JQ1kO3S6KQ2AO2S6LO2fAQ6FQ6IQ6LfT!s1$KQ2AfSQ1^O4O4!$H'%!sz$!tr%!#El$^!#El95O!#El<!#Gn&!#El&6MQ5?!uX36H!t3&6MQ5I!sD4J!sD,!#L#%=O1S6NO1S6O!sT&2A!vW$2S6PeQ6Peg01mGQ6Mf^Q3cg01nOS6Q!#4/$noS6!wE$Sg0207S6TQ1@Q6RQ1]Q5?O4Q3cQ6SQ!s=,fQ5I!s=6iQ6OO4Q2FQ6S!#@1$O3S6UO3S6VeS6WQ6VQ6F!}3+p,1BO2S6XQ1K!x`%!}Y$YO2S6Z!sL$!#88'`O2S6[Q1KQ5`Q1VO2S6\O2S6]!sM0!$OH-6^Q1K!$L=-!#wp'8O1S6_O2S6!s|$aO2S6b!xy&cO2S6d!xo$XQ6Y!#8\$p-0Q!#>1n5qg020WS6e!sE7f3O6S6fO7!#6t+z!#5WBi2E4__p!$D8$E!t~&1GQ5tf1O2Q2~!#4U3Ef0Q6Y!#;i+!#A%0!umx6fQ5r!uM-5r!#7~G!uE,f1Q5uO2Q66!uE81HQ1C!yj'g!uQ:O4S6h!xN$]Q6c!s/$[Q6\!uhy2]Q!x71d!uhRQ2m!x/%o!uh:f^f]O2f^fU!u]1S6i!#F&_!$M:@!#JM06j!#JMH2c!#Es3T!#9&$k!sq+l!#DNG!#`$&0!#`$26m!$Ku$Q1V!#D<2f^f5!#D714!xm$bQ2!#8K$^Q6a!xvz!v5@W!s+$2O2!#Ib06nQ!~dR!yS31HQ22f0O2S6o!~f?25!#5~+fM!~i~!~i/!#L6CY!v8'4!$LT'S6p!v//!#LxQ8!#Lx,!#4$T1Hf0!tZ$S6!$Qd$f1Q6`O2!vp93!vp=O4Q1^O4S6r!#?>'!$`F'21;S6sQ4`f_!#?@:`!#?@<!#`<$[f]O3S6tQ6t!#?L-uQ5;O2S6v!#FE%v!$eZ%!#<//6sQ6uQ5=O2S6w!sO&w!|[$!sO86NO2S6x!sO&x!v-$O2!#?`,yeQ6yeg022?Q6uQ3cQ6Qg023HS6zQ1@O2S6{Q6TQ!s4$Q5;Q1u!#?=%!s=/=Q1V!s=56NQ6`!#?T%{O1S6|!#?W&}O2S6~eS70Q6~Q6F!{u,1I!vP7]f_O3S71Q71Q1~Q1Ef0O6S7!uj$KQ7!#VO$LO1S73O2O2i2F1x!xY$FS7!x/%!t-;!sz,!#O#$!t#%5!t#&5!$S\+!sr$6!srJF!sm%!$fR%77!sm28!smI4m!sm%!#LF%79Q!uU%!sm':!#AI$7;O2S7<O!$NX$23gS7=!su,f0!#dQ%!w'0g025?S7>!sN1S7?!t9&?!t90eQ74eQ6FQ76Q7<!t5%6QQ7!t':Q35!sB&S7@!sw&@!uy0eS7AQ76!sz%8Q7;Q7AQ78!s6%:!#;[%7=Q1~!t0:7>!sB&S7B!t0&B!u%3:e!#J:'O!xs3g027iS7CQ4`faQ!#r^;^!#P|,7D!~6=!wy'!~&'7E!zb%3S7F!tm&F!tm0!xo37CQ7E!zB-3S7G!s_&G!vX0!s_:F!sZ%H!sZ&H!sZF!yt$3S7I!sZ&I!to1!#3%&O2S7JeQ7Jeg028nQ4`f`!vO=]!#>-,!#5\A\f^O3S7KQ7K!vX,!#3I21EQ73!s=6!#oG%1P!sB6F!s=84m!sp%!#43&O3O2S7LeS7MQ7LQ6Fg02:7S7NQ1Af`Q7EQ6Tg02;?S7OQ2hg02<EQ!#sk%CO3S7PQ3iO4S7QO4S7RQ1GQ!sb0Q!s]$Q7PQ2!sM$SO4S7T!}h&U!#r{37D!#r{&7V!ws'J!wv$!#jI1_!zQ/W!s[+XQ1C!#W9%O2S7Y!|B$;S7ZQ6F!xe'VO2S7[!s{&7V!sX,S7!#H,0!#_?;xQ5gO3S7]Q60!#^v&!#]q'!#]io!#NW;Q!#NR94O6S7^!#?cKaQ2YQ!$_v'S7_O8!#]ZH!#?^0!#]c&65f3O!$yL$I!#]E'68!we$S7`O2S7aO2S7b!#]&:!#@#'6Yf`p,1Bf7!#M2$5!#@$-S7c!woC{!s+$|!wo&d!wo$S7e!wr~!wr;7^!#P\0!#nhFBQ3<O3Q2Y!#b@+S7f!wb`f3Q66!wb&bQ7a!{]/g!wUEg!wU@hO4!|['IO2S7iQ5PQ7VO1S7j!$L2-1bQ5QQ7EQ5?O2S7k!sU&l!tf,k!}w1meg02=KS7nQ7EQ7PO2S7oeQ2hp-0g02>PS7p!#3i&QO3g02>mS7q!#4/&g02@1S7r!sI-S7sO4Q!sv&sO2!$1F,101S7teQ7R!#<p$TQ2A!#4P%!#4<'7YQ1GQ2@Q!$VF%2@NS7uQ1Afa!$^7%g02ANQ2:Q1C!#}W%S7vO4Q2i!$68$!#4A&w!#\P%7[Q7\O2S7x!t$/Q!s{%`Q1a!vg$!#~C$2iO3S7yO2S7z!#lo/!#jh~!#jh77_Q7fO7O8S7{!#ilR!#iM$7bQ7gO!#hl>!z00!#hl/Q6FQ2@Q7y!$$%jYQ3<O!$#sA2@!$#k&!s+$CS7|g02AnS7}!z-&VQ1FQ7cQ7h!tf%g02C=g02ChS7!$,e+1F!{U&!$8b&CO2S80g02DBS81!#=?%7~Q3IQ1Hg02Dg!sb,!sZ&!$kY$!#VS,FQ1C!s<'!sv$2O<!v5bX!v5I80!v5'!wj&CS83Q1!%6K&7Xg02EIS84Q1;f0O2S8!#Ju%85!~P$XQ!$nN&S86f[f1g02F!%B,'!#>2-`!#>2,87!#>2&88Q!t&%!s=$9O2S8:!t,$9Q1bQ88!t,$S8;O2S8<O2Q1GQ!sG2!#pL$O2S8=g02FZQ8:Q8<!sL4!xm$!#HQ$CO1S8>O2S8?O2g02GC!sZ$:Q2gp-0Q8:O2Q1X!s1%Q8:O3eO3Q81!{i&1K!ss0K!s=%g02GiQ1Kf1f0O2O1i2G1y!sJ$G!sP&89Q89!xS&89O2Q8;Q8?g02HG!t$'!s%/b!t40!s19b!sS&!s{$g02Hm!t[+IPQ1b!t[&4O2i2H1m!s]$Hi2I1n!s1$IQ88Q88!tb'8!um$!s1%Q88O3eQ3JQ8>g02J4!#En&!#=E$I!{D$!tc86z!sv&3If0O1!#Lg+!{J$82O<OBO<O6f0O4S8@Q8=Q2=Q2?Q2CQ2DQ!%70$28O2S8AQ!%6}'2!tk$K!s1$9!#3}0S8B!%6@%!%6h$28!%6h+!tJ$1S8!%6b0!sh0!sF$!tF'!z`-E!tK,!}_-!$4@$7!tP3F!tP0!sV&!tU5G!tU0!sm0!sF$H!tU'UO2S8I!tP-U!tK+!#bQ/!tK$J!tK1U!tF5K!%9Y0V!tF3L!tF&6_O2S8M!tF,6_!tF+!#\s/!tF$N!tF06_!tF5O!tF0!#]]11S8P!#@t+!yo&!#D61y!#D?3~O3!$$$$8Q!$%&8!$%a&nO2S8R!s:&7]!s[$!#Id3!#Dr-IQ1@Q2Kf!s1+!#6m$f3!%0k%4!|X$4S8S!$0Qw!$u71!%'<$!%:3$RO2S8T!%'G$8UQ!%&f%8VQ2Y!%8M+!#8]A^Q2e!t3&8V!$5Q$!$%2&S8W!#GCC!t&?8U!#ko08X!#H:Y!#M'96O6!tOBT!%=X,1!}x+Y!t_+Z!#I7-!wc:_!v_M!$~c-8YO3!vj0[O8!#I`Ji2J4__x!$|Y$Ji2K4__x4!s4$K!s+$E!|-3!#<E&f0Q7`O2S8\f!#4E$f1Q1bQ8\!#;T,]!#o#+4!#5/-^!#o&$8_Q1Gf6Q1Hf5f4O2S8`!#<M$1Hf3f4!s|%4Q1bf3Q1c!s{'a!#Cw1!#C}1!s+$J!s+$K!#KD'!#Ac+flO2flfk!#>1%=O2S8bp,1Bf;fCfcO8!#?p$i2L7__sat1!vY%Li2M!s7&!vd%Mi2N!s7&6!s7$Ni2O!s7&7!s7$Oi2P!s7&!s{%Pi2Q!s7&!#D/$Qi2R!s7%2!#A7$Ri2S!s7&1!s7$Si2T!s7&!#r/$Ti2U!s7&!#k1$Ui2V3Hx!sf%VO2i2W2Hx!x%$W!#;=$O8O4O4Q7iQ!#Ma&7m!#JG;lO1Q!#K3/S8ceQ!#L~+Q7PO4S8d!#MX%Q!#MS+SO3!sN0r!s?-S8e!#MI'8e!#MI38feQ7T!#bD&g02JY!sn+3cQ6Q!sq%O2S8gQ7QQ3cQ8gQ7SQ2FQ8g!#6C$S8hO4S8ieS8jQ8ig02KbS8kp,2fxQ1Ag02LnS8lQ4vQ3cQ2hQ3iQ2FQ2hO1O3S8mQ3cQ1>Q6RO1g02NBQ5!};$F!s;'!sM%nQ6UQ6}Q8hfb!#`E37W!#`9%S8oQ4d!#`:6^f`O3S8pQ8pQ1~O4S8qQ4hQ3z!$sV%3z!%ah&;Q3z!%c}$8rfaQ3Wg02OGS8sQ5EQ3}O1S8t!v;$RQ4l!#IQ$!s4,!$;J%!s9/F!s4/4m!s40n!s40o!s40p!s40q!s40r!s40s!s4+6O!s=-u!s=+5G!s/'I!s/%g02PPQ4kg02QXQ5@!$U'$g02R`Q28g02ShQ5@Q6O!zG%!#q{$5E!$Ig'1O2Q8uO2S8v!t$&8u!tH-z!tm0{!s40|!s40}!s40~!s4/50!s40!vs052!s403!s404!s405!s406!s407!s408!s409!s40:!zQ%!zN$3!s$aS8wQ3cg02U0S8xg02V6!#el&FQ8!~`$FQ8x!{]%yQ1DQ6NO1S8z!t]$!#ty1!%nkC!s%~!s%7O!$|o0!s$3S8{!sGA!s$ES8|O1!#wg8BQ!t,$!#wl6!#k,7!%[S$2Q!sx$1S8}!#km<!sB8F!s=84m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!xQ952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=%!#s1,!s$`S8~Q3cQ7OQ7P!s/,2FQ7OO1O3S90O3S9!#5y$Q!sD$OO2O1S92Q90!tk$Q!s%'RQ1@O2S93Q6zO2S94Q6RO2S95Q6TQ!s4$!s/$3Q6z!uF$R!uF$?Q1IO4!#dx$5@!#5z$95!tJ%6O9S97Q6CQ2g!$+&$W<S98Q2H!$Ig$2S99!sz$!s9+Q!sU$O4S9!#[4$Q99g02XES9;Q1AQ!#@;$2iQ8mQ8ng02YFS9<Q3z!#?j$g02Z!td$8oO2S9=Q8hO5S9>Q!$K$&8Q9:O3dQ2jg02[2S9?Q16f0O1Q16!$iM$!$GK$6f2O1f1f0!$f]'84f3f2O2!s/%1O2O3S9!&%j'!sI'2f1!sI%2f0O2!sc&6f3O1!sA$!$[~%S9AQ9!$:#$6f4O1!t$$!sB&g02[Pf2!tJ%f0n20!#DF&12!s-%0i2X2b!#Z^$Xi2Y2b!$C?$!#w=$IS9BQ!uM49ApB112X!s+$Y!s+$IS9Cf0Q1;Q3{Q1aQ3zO1S9D!#[l&z!#\d+4!sK%!uO$Q1;Q9DO2O3d!#bw%<S9Ef!v;$!u&$L!%FN02\4S9FQ4`fc!#}o987!#}cB_faO3S9GQ9G!$%=,9Hg02]9S9IQ97O1S9J!wt%GQ!%D~&Q!%Dy$2^=S9Kg02_EQ6Ug02`MO2S9LQ9!%%_%iO3S9M!$M3%!$x1$e!xP'N!#Mc,>!uH%aPS9OQ1AfbQ9HQ97O4!$|:1cQ8rfbQ3WO5S9P!$|=,!$N4$!u/$bTS9Q!u/&RO2O1g02cVS9SQ9Hfbg02d]S9T!sG&U!%-R'!#OV$!xW$?!%'j1!w+%d!$%u<a!$%uL`fbO3S9VQ9V!w8/WQ!w'0!vR2f!vR'X!vR2Q!vM%cQ9W!vM7dQ3{fc!vM&Y!vM5WQ!v@%Q9SQ9WfcQ!v-:!%$l=eQ3{fd!t1&Z!%EJ-~Q3\fd!%$V3b!#TH,9[!%$VJafcO3Q9[O2S9\!%$S/9\!%$S19]!%$SM9]!tM$3S9^!%$SI9[O!$\i&O!%$S8g!%$S79_O!%=i-!yp/f!yp=c!ypMbfdO3S9`Q9`!yp/a!yp@h!yp'b!yp9eQ9a!yp7fQ3{fe!xe&c!yp5a!yp/afe!yp5!uu,g!uu=d!uuMcfeO3S9dQ9d!uu/eQ9Jf1!uu51Y!#9b$Q1Yfi!u{'f!u{9fQ9e!u{7gQ3{ff!u{&g!s=+1!u{'e!u{/eff!u{3!|e>iQ3{fh!t%&h!|e4h!|e4f!|e/i!|eKefgO3S9jQ9iO2S9k!|h1k!|h3l!|hOl!|h'm!|hKi!|hCk!|h9n!|h0!yk%i!yk:9i!y_=9jQ9j!yS/oQ9Jf3!yS86!yS'l!yS'p!yS9iQ4`fj!{I=g!{IMffhO3S9qQ9q!tt/r!zZ7jQ3{fi!yW&s!s=+4!zZ'r!zZ/rfi!zZ4!ui57!ui'm!ui't!ui9jQ4`fk!ui=h!uiMgfiO3S9uQ9u!ui/v!ui7kQ3{fj!ui&w!s=+5!ui'v!ui/vfj!ui1!}C>mQ3{fl!t#&x!}C4l!}C4j!}C/y!}CKifkO3Q9yO2S9z!}@1z!}@3{!}@O{!}@'|!}@Ky!}@Cof!uR$}!}C5~!}C0!yY29!yY$9}O3S:0!yS9mQ4`fn!yS=k!ySMjflO3S:1Q:!$Hs-:2!yS7nQ3{f!#4X$S:3!s=+8!yS&:2!yS-:2fm!yS2!u5+nQ4`fo!u5=l!u5MkfmO3S:4Q:4!u5/5!u57oQ3{fn!u5&6!s=+9!u5'5!u5/5fn!u5/!{`>qQ3{fp!s}&7!{`4p!{`4n!{`-:8!{`KmfoO3S:9Q:8O2S::!{c0::!{c2:;!{cN:;!{c&:<!{cJ:8!{cCs!#9}7:=!#9}0!x}$pQ4`fq!x}::8!xq=:9Q:9!xe/>!xe7rQ3{fq!wf&?!s=+<Q!$u_'r!zI=o!zIMnfpO3S:@Q:@!tb/A!yl/Afq!yl1!tx0sQ3{fr!tx&B!s=+=Q1a!#mv$:CQ3\fr!wX42:fp!yk/!$MG&!%>'&!yp8!u96ofqO3S:EQ:E!%@z-:DO6S:F!z01F!z03G!z0OG!z0'H!v%&S:I!$2K'!v4%!ux3!wr%s!y>;!$W%=!uG'!wZ+JQ8t!wZ+JfrQ8yO3S:K!w]9tQ3{fs!w]&L!s=+>Q!wU%s!wU7q!wU/M!$:5&:N!$F[$:O!w[NpfrO3S:PQ:P!w[0MO6S:Q!w[1Q!w[3R!w[OR!sZ%SO3S:T!v&&!}w%ef0O1Q:I!%ps%:O!t}$!vD0uQ3{ft!vD&U!s=+?!vD&t!$G0%!umLqfsO3S:VQ:V!%HF1r!vz,O6S:W!uy1W!uy3X!uyOX!zV'Y!uv+012;f0Q:NQ5PQ:NO1S:ZO6!zc'!x~::NO1Q!vh%[!yl'9BQ!#^2'~Q:!$By&3}O!#^&1~!#^&':C!#^&/!#>c&!#z7$}!#z7,}O2dO3Q:C!&'4%<Q:CQ1<!wj2wQ3{fv!wj&\!s=+Af0Q3\fv!#:H3t!{+/]!{++^O1S:_!x8LsfuO3S:`Q:`!{#0]O6S:a!x+1a!x+3b!x+Ob!x+%!uW&cO3i2Z1b!x1$ZS:df1Q3~f0!x'+!uv'vQ3{fu!s\&e!s=+@!#=X%u!v64s!v6/f!#=XA!v06rftO3S:gQ:g!v00fO6S:h!v01h!v03i!v0Oi!{6'!#Ij$O3g02e`S:k!#@\:xQ3{fw!v&&l!#@\3w!v&4u!v&/m!y:+n!#@_CtfvO3Q:mO2S:o!uj1!&#r2:p!ujOp!uj'q!#@\JmO!#@\&S:r!#@_9z!#@_8s!#@_&!%6C$!~t&!|j-!vW&vQ!|@;35Q:`Q:]O2S:t!u~1t!u~3u!u~Ou!u~'v!u~41YfA!&5s'!v,4]O!#Cc-S:w!v,01YfC!#RD&y!v35S:xO2S:yf0Q6FQ:wQ:xg02f:!tE+1`Q3aeS:zO2S:{!#=p+w!#=p:]!#=p=!#3[%!#=p%g02fXQ8wQ:z!}H&!uU%:^!uD&S:|f=Q:zO!$S4$<Q:|O2!&9%':{Q:|!#6?'!sa&n!sa&!s9$X!%ng$!vS62:fv!#:6,!v_/!#4-$g02g\Q1@!t%'!si2:m!%Nn/:r!$Tg&<!v{%Q1a!&?Ei!%QK-3>!&:I_!%Dn$!&GO&!%P~0Q3C!ux%3!y-$!$Z`+wp!&:R3O8Q1YfB!zP$!&Eg$[3A1!sI%[!z;%f;f1g02h9f1Q3hQ3hQ2jf0O5O2i2\2Hr!tl$\!s+$>O4S:}O4O4i2]3Hms!sn$]!#<1$!s2%i2^4__rc!s4$^!s\$]i2_4Hinv!s4$_!$RC$n211!|m$1012!|v&!sF$<i2`3Hf!tE%`!sSEa2H!&6j$a!sRC!#3T%!sL&0!sL-12F000i2b1e!u-$bi2c4Hso!wx%ci2d3Hfb!s3$di2e3Hv!s3%ei2f5Hpin!v#%fi2g4Hsc!$?F$gi2h3Hs!v$%hi2i2K!&U{$i!$c>%iDS:~Q4\O1S;0!%a&,!%G0'BQ2iQ5CQ5HQ5JO4S;1!#{6'3S;2Q!%a`-!sB,Q5XQ5ZQ5[Q!%^B'!%]~$:~Q5_O!#yJ$!%]v0:~Q5a!s@,!$lZ?7dQ5d!$q=]g02i]S;3!|V85kO6S;4!$KVY!$_GE!&a]+;5Q7^O7S;6!t<+!tc;nO6!$l{\g02jAS;7!#3s$S;!%&e$!$H1+2O2S;9f3O2S;!&E9&69!$r,%!&Dc$!sc'!s+2!$mN41Hf]f\O2!%P8&fT!$mQ0Q5\Q5vO6Q!%W@:1!$r9<8RO3Q61!$Ts:!$UG'cQ1@Q4p!u/$!%WN+!$Tp,S;;!$Ts2!$Tn/2!$Tn%3O2O4f!$du'O4S;<!$TxB!yQ\;5!$P]D!$Qi'[O2S;=!$PR+;>!$T>_;=Q2eQ!%@<+;?!su+64!$QTL!s+$J!x7,!z$%;9Q1Hf2!vl$2S;@!$P4%VO2S;A!zI'C!$y>$Kf3!%MB$;BO2S;CQ!$sP-1bf4!#Eo%5!#Eo,;D!%Wu/;E!so$Q;!&0n&!zx8!z~7Jf0f\!zw,fY!$nG$7!z~/O3O!$PN$!%X/&:~Q6:O1e!s/$;O1!%WU/;1O4eQ!%WH$Q!%WC6;2O3O4S;FeS;GQ;FQ!%W>$!%W1';1Q6BO3S;H!%Vv2;HO4S;IeS;JQ;IQ!%Q9'6ZQ6dQ!%J$7!%G`&!$|3<g!%$n@!|99K!|21!|/D!#5986jO6!$|_\!%BRE!|=-!t6C!{e/l!{eR!#6x,6m!#66'!$|~$1Hf1!'8Y&!{P$V!zi%68!$ez3!#6a?!#7`'^O2f]f^f5fUfZ!zW&!%Iz,!%Bf$!%@:%Q6~eS;KQ6~Q!%1q&Q7RQ!%0b'7VQ!%/\$7[Q!%/>,!uE-2!$yiM!#5]D;!x][!%/2<5O6S;L!xN-!%-]$!x+Oi2j4__p!#O^$j!uv0;8Q;:!#4^+2O2f5O!%-z,3Q1WQ8^!#V0&!x=H!s+$jf0Q6YQ1Hf`f_O2!${M&fW!#4-5S;M!}{3!}~6}Q7e!}~=!#:cf!#9gD!|S-!#;OQL!%/f0!%/-$!#9zP!}A3!x,&@Q;A!$cJ$;BO!'2r'!#9M%;!%9A';N!%/S,;O!#97L!}Z+6gf_!x6,f\!x8%8!x81P!$`u,7meQ7oeQ!%,e<!%+n$7xQ!%+811@Q!#@],!xJ~!xJ97{!#>^_!wY%!#>#-;NO2Q;O!#=NQ!w46!|F0!%+o+7|Q!%'F0;MQ;PQ!%$Q$!%#w$Q!$y[48AQ8BQ8CQ8DQ8EQ8FQ8GQ8HQ8IQ8JQ8KQ8LQ8MQ8NQ8OQ8P!uZ,!}T6!#Ev$oO2!}e,!$sq-!sU28RQ!$tg+!$t56!$sdD!$qdD!#='98X!#='[!#LxE8T!#WB&!$p}/!$ovN!~L-K!w:08]Q8_!#<m-!#;}-5O2Q8`O2Q!$n[Nf0!$nF$bp!$n<+!yy/L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!#bG%!$lq88ceQ8deQ!$k>0Q8ieS;QQ8iQ!$jV+Q!$jQ-2!$jQ-;RQ!$j,0!$ik$!$iG'!$i,%Q!$i$%zO1S;SQ8wQ8yQ8zQ8~Q91Q!$TH$96O9S;TQ;HQ2gQ!$S,3!s@$O4S;UO!$S,%Q!$S$1!tZ%!$RZ/;U!$RZ$Q!$Np<Q9FQ9HQ9IQ;TO1S;V!$Mk7Q9KQ9LQ;!%Zx$3iO3S;WQ!$MC3Q!$M>,;T!$#>'!$M&7Q9Q!tA&X!$5U'HfbQ9T!s=&YO!$LsH9WQ!u+0;WQ!$KX?!tg/!$KD7!t_-WfcQ!tW:!$-^5!$K00{Q!$I4+!$H5:9a!u25!$Fr>!u2/!$F^7!u2-afe!u25!tF'eQ;V!$EW,;WQ!$E=?!tF/!$E%7!tF-eff!tF3!vJ7h!vJ2!$Bn'!$Ao49oQ;V!$A$,;WQ!$@f<9r!t|0!$?K7!t|-rfi!t|4!t4,!$?1;9v!t40!$=n7!t4-vfj!t41!v07x!v02!$;^'!$:\4;WQ!$:H<:2!tj/!$9,8!tj,:2fm!tj2!$9,,:5!sr0!$7j7!sr-5fn!sr/!u\6!$7V0{Q!$5W+!$4X9:>!tP0!$3U4:A!tP/Afq!tP1!s]%!$/@-9DQ!$/k+;Z!$/kD:JQ;S!t0$!$-o2!$$[/9DQ!$+37;Z!$+35!$'w/9DQ!$%u7!$%m:9DQ!$%[,E!#qC%8rQ9D!#qC'9DQ!#}V${!#}V,!#}B0{Q!#{''Q!#z~4!#zj0{Q!#xk+!#wiF{Q!#vC+:yf0Q!#mv$pB!#mo2!s+$!#mg%!s+$_!#l^G`!sLH!#mRc!tl$!#m'$!#l_$d!s+$!#me$!'G_$g!s+$hi2k3Kn!#lx$kf0O1n10212Z12>01021112b1112I!sU$Z!s+$>!sT$@!&jQ%0f1O7!te-@!&pH$0!&yX$!sA'!uHC!&S\$9Q1GQ45Q48Q4@f0Q45!y,&44!s+$A!s@$F!#3I,@!se$!&hP044!&hP$;[!&hP144!&hP$;\!&hP'8!t/'7Q1!&hP&;[Q!&hC&;\Q!&h6E44!&h6:4Lf2Q44!#}R1!&f/+!&e04!s4$B!tX,!u0&7!&e%,;\!s<,!&e%&Q4RQ!&dB-!&d4A44!&d4<47!u$6!&b5'!&a614\Q6?Q6>Q6EQ6D!#bY%!%tA$!#\H$8j!#El78m!#EY=43!$4i%43!$4i+43!%/z$;]!#Es-46O1S;^!#Es>_!$r7%!#Es4_!$qz$;`!#Es:!tt%9<Q43!tz&!$qc&;a!#F/-`!#F/&!$7`+44Q1aQ43O1S;b!#}z%4!x/$!$7h,44!$7h';b!$7h/S;c!#FzE_O1S;d!#Fz?d!#Fz,e!#FzA_!$G:3cQ;]!$m:&;f!yC-!#G6/!tU$g!#G63!s=$h!#G6M!u@/;e!#G6A!t{5dQ44!$kh&;i!t{5WQ!ts-WfcQ!tk:!$kh?44!$kh&;j!t1-47!#G^I!uZ3!#G^?!uZ5fQ44!$gR&;k!uZ5a!uZ/afe!uZ5Q!#Gr+d!#Gr-e!#GrA!tZ5gQ44!$f1&;!#<e+!#H--g!#H-0h!#H-B!sj'iQ44!$f1&;m!w-2!#HBAd!#HB-e!#HBA!uL5jQ44!$`{&;n!s=+!#HV-g!#HV0h!#HV7e!#HVA!tH5kQ44!$_Z&;o!s=+!#Hj-g!#Hj0h!#Hj@!sh'mQ44!$_Z&;p!vl2!#H~>e!#H~A!u:5nQ44!$[A&;q!s=+!#I:-g!#I:0h!#I:=!t-5oQ44!$Z:&;r!s=+!#IN-g!#IN0h!#IN>!sf'qQ44!$Z:&;s!v@1!#IbG!tx5rQ44!$VM&;t!s=+!#Iv-g!#Iv0h!#Iv2!sZ'sQ44!$UF&;u!s=+=Q1a!#;G%v!#J:-w!#J:1!sY3!#J:%^!#J:7!sP'tQ44!$R'&;!#OJ+>Q;v!#JN9w!$O[?44!$O[&;y!s=+?!st$!#JbA!tL4!$M?647Q;v!#<U&6!#<U27!#<U+v!$M?<46!#?T,6!$M?$;v!#Ka';vQ!$M?544!$M?&;zQ:c!$=\&S;{f1Q47!$Jd744!$Jd&;|!s=+@!z&$!#LH=!sO'xQ44!$HH&;}!zj2!#L\A;z!sV+A!sV$!#L\~!#L\~!#L\X!sp$i!zm%0Q!$&D$!$%j-!#{Y-!#d}9!#dj?43Q!#Eu13O1S;~!#Eu=<0!#dj:!s@$O4S<1!#dj@!#Ea/<1!#Ea%!#DnF<0O1S<2!#Dn><2!#Dn+<3!#Dn@<0!#5['!#DZ;!tA%4!#DZ2!s=%5!#DZL!u+0<3!#DZ@!tg/!#DF7!t_-WfcQ!tW:!#965!#D204!#D2H!u24!#D2>!u2/!#Cv7!u2-afe!u25!tF'eQ<2!#Cv,<3!#Cv@!tF/!#Cb7!tF-eff!tF3!vJ7m!vJ2!#CN@<2!#CN,<3!#CN@!t|/!#C:7!t|-rfi!t|4!t4,!#C:>!t4/!#B~7!t4-vfj!t41!v07p!v02!#Bj=<3!#Bj@!tj/!#BV7!tj,:2fm!tj2!#BV0!sr/!#BB7!sr-5fn!sr/!u\7!#B-/4!#B-G!tP/!#Ar7!tP-Afq!tP1!s]%!#A'-;b!#AV,<6!#AVH~!#AV7!#?t0b!#AB8<6!#AB5!#A-0b!#A-Qb!#A-,;c!#@F%;]Q;b!#@/+bQ!#?\$4!#?\,!#?H04!#?H?!#?404!#?4Q4!#?4~!#?4~!#?4_!#dc~!#dcF!sD-2!s/$!s'$i2l1o!tF$li2m3Hg!$%r$mQ3of4O6Q3^Q3oO1g02j^Q3o!$2c%!'vE'_f7O!'mC0!&dU^!%vm9nQ6pO7S<!$'t+<!'%/J6oQ!&\N$GQ!&`M$1O2Q1Hf1!&^F$!%}~-7f0!&\T,<O!'xl4!$_E-fKQ!'4g0!$A>$<i2n3H!$\W%n!s9'o3Hr!y3%oi2p2HF!s2$p!w0'!#P{;I!x[%!#4?$!}$-2!'Pi'sQ!'[SCHQ!$aP1fF!u1/!$jt+^Q2tO1O!'o0;1`O!$f\72s!ss-O3!#DL1!'nF%`Q!'nO-3e!+Qk+3e!#MW$!sF0!+S$,3!+S$$Q!'nk&!#E;%!th&!$ji$K!$ji6!#9%+ei2q4Lil!}i%qi2r4Lai!s4%ri2s4Ln!s4&si2t3Lh!$]n$ti2u3Lw!s3%ui2v3LI!$0s$vi2w5Lstrm!s5$wi2x3LH!$N\$xi2y3LPV!s3$yi2z2LW!s2$zi2{2L!$1>${i2|3Ls!xq%|i2}2Hk!t|$}i2~3H1!}n%~i303H13pB013!s9%ni314Hmap!s:$1i322Hn!s2$2i332Hg!s2$3i342Hc!s2$!%}?$Ii351!t1$35i361!sN%!|;%Hi374regs!s:$7o").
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
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc1). intros i Hi. cbn beta.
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
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc2). intros i Hi. cbn beta.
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
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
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
  ltac2:(KReplay.run1z (kr_t_FillWin6Ap ()) [] "#2e1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1Bg02l;S1Cg02m[S1Df1f0O2g02nnS1Ef1O1g030CS1Ff4O1g0082S1Gg008MS1Hg008iS1Ig031YS1Jf3O1O2g009GS1KQ!s7%g009cS1Lg006VS1M!uB/NQ1MQ!u9%OO2S1PO2O2Q1GQ!t&$@]S1Qp,2ds!tU$38S1Rf4O1O2Q1HQ!s2%g00;DS1SQ1NQ!sS+O2S1T!sq,Q!tp$4TS1Uf5!se+!s2$Q1R!s9%!u,$B7g005OS1VQ!tv&!s%%1!s+1!s%2!sM/!uN&WO1S1XO1S1YO1!s$,S1Z!s5/!s9%[!t:7!s/%ZO1S1\!sW3]!tk:!sO4^!sO1!tY+S1_p,3memp,1Sp,2spp,1pp,2zp!v_$p,3HFWO<!v\'_!sJ$O2S1`Q1H!s3$Q1LQ!x+&!v+2!ux&aO1S1bO1S1cO1S1dO1S1eO2S1fO2S1g!w5$C>Q1VQ1[Q1]Q1^Q!tdRIp,1SO2S1h!yD%?bS1ip,1Sg00DDS1jO2Q1f!xH&EL!t9\K!yU$0FRS1kp,1p!yu%l!tR$iQ!s:'Q1T!t>&S1m!tA$GZ!uT`g00HaS1n!tA,o!tA'n!tA3!t>$Ig!t>cJnS1p!t>,q!t>'!s:&Q!|t$g00L4S1r!|y-sO2S1t!tX,MQ!tXcNZS1u!tX,v!tX'!s:&g00O`S1w!uu/Ph!tCcQoS1x!sI$!tD%y!xj$iQ!s;+g00S4S1zg003nS1{g00TFS1|g00U_S1}!v1'1S1~O2S20!y$'2!#5l$W7!#4Q+Q!v`+!s,$g00XN!u7WS22O4!u<'!~L/;!tW$23O1S24O1S25!#5v/26!sX$!t],!sb/!s%'24!#3U,27O1S28O1S29O2S2:!uJ$YU!uJ<Q!ti23!sH/O2S2;!s@$r!tQ1!t0%<O1S2=O2S2>!t5$Zl!t5C!x3&\BQ!wO/2?!se$]]!ttIIg00_3!sh1@O2Q1KQ2@Q1PO2S2A!sx$`O!t_FiQ2?Q!sg$20O2f?Q1FfDO1Q1Gg00;aS2B!#=?$<;S2CfEg00=<S2DQ15!v'$!v$$!s<$_S2FO3S2G!tJ$>^S2Hp,1SO1O3Q1GQ!sn$Q2CfEQ!sd&NQ!sW%IO2Q2Hg00ahS2J!#7a%!xY2aO1S2K!xV,LO2S2MO1S2N!t,;!sh+!yp$OO1S2PO1S2Q!tE&R!tE$Q!#76$!sU-1!#:M,!s8/!sm$SO1S2TO1S2U!tW%VO!#:m-2WO2S2XO1S2Y!tf>1Q!t^%ZO1S2[!t^&\!t^&Q!xF-]!uS@!t\%^O1S2_!sk&`!sk&M!#;-,2!v[$b!sq=!uG%c!si&d!si&NO1S2e!tO>YO1S2f!s\&g!tG0!vS%:O1S2h!v9'iO1S2j!v4@1X!sQ%k!s{&l!wi'!v4,g00@?S2m!t2&!t,,nO2O1S2oO3!xz<1Q1WO1S2p!sX%q!t4&r!u1,!vO&sO3O2!s$/g01?kS2tQ1>Q1>Q2tQ1B!s%$Gg01BdS2uQ1Vg01CgS2vp,2fxfH!tJ$<!yo4!yr2!s>-!{F,O1S2w!s3,!s;,x!u%&yfGg01DhS2zO5Q!tA'1!tA=!tD'!s}9{!s}&|f0Q2zO5S2}!wn%1Df0g035nS2~fF!#Em$GQ1EQ!s5&1!s5$Ff!s0&!w?+1!w?-XO1S30!t0%31!x@,tQ!x4&!w;%32O2S33O1S34O3S35!sw;2pO1S36!sw&7!sw,!#>A&!sp%8O1S39O3S3:!sp<OO1S3;!sp&<O2Q2]O3S3=!sW<SO1S3>!sW&?O2S3@Q2HQ2JQ1RfFO1!#:]-!#5O$6Q15O1S3AQ2Bg011YS3Bg01IcS3Cf0g01JjS3DQ3AQ3<Q!s/&?!s/'1!s/'7!s/&!tX,KO1S3E!tX$!sB31bO1S3F!sB99O1S3G!sB$g00cmS3HQ3AO1S3IO3!s$/S3J!{^$KJS3KO3S3L!v1,3f1O2S3MQ2CfJf1O2O3!#Nl$i201rpB1120!|O1O2i212m'pB0121O2i221R!s3$2O2f0!t%,GQ2G!xA$!#927HQ!#8|$N!s>5RO2Q!#6s3HQ!#6U$]!s>5`O2Q!#5k3HQ!#5U$e!s>5gO2Q!#4m3HQ!#4R$!#3|/HQ!#3Y$!#3L3!sa0I!uA:I!uA:I!uA:I!uA:I!uA:I!uA:I!uA7I!uA9Q!#5`6Q2uQ1V!#4;'LQ2yfKQ!#4O$!#3U,Q2~fJ!#3P0J!#3P4!~]%!}q%!}F/!|~/J!|~63AQ!zg+!z^%N!z^/!zY9!zS'!zN7K!wm:L!wm:L!wm:L!wm:L!wm:L!wm:L!wm7L!wm:!s_/M!u#:M!u#:M!u#:M!u#:M!u#:M!u#7M!u#7!ylGPQ2yfO!yl9N!yl1N!ylYN!ylHR!ylaO!wS:P!wS:P!wS:P!wS:P!wS:P!wS7P!wS8!s]/Q!te:Q!te:Q!te:Q!te:Q!te7Q!te5!y8GTQ2yfS!y89R!y81R!y8YR!y8HV!y8aS!w9:T!w9:T!w9:T!w9:T!w97T!w96!s[/U!tK:U!tK:U!tK:U!tK7U!tK3!x\GXQ2yfW!x\9V!x\1V!x\YV!x\HZ!x\aW!vw:X!vw:X!vw:X!vw7X!vw4!sY/Y!t1:Y!t1:Y!t17Y!t11!x$G\Q2yf[!x$9Z!x$1Z!x$YZ!x$H^!x$a[!v]:\!v]:\!v]7\!v]2!sW/]!so:]!so7]!so/!wLG`Q2yf_!wL9^!wL1^!wLY^!wLHb!wLa_!vC:`!vC7`!vC0!sU/a!sU7a!sU,!vpGdQ2yfc!vp9b!vp1b!vpYb!vpHf!vpac!v%7d!v%,faQ1EfcO!#UN'{Q1zQ1{g01UhS3Nfd!ub%T!wX,!sH+37KS3O!sH'!u@+!sO68cS3P!sO'r!sO2g03:;S3QQ1|Q1}!sL$1Q1~!sn-g03;IS3RfdO1Q3R!t77Q!sB$!tS/!s?&r!s?%!tC,!vV,!xuGiQ2yfh!xu9g!xu1g!xuYg!xuHk!xu\!wL&Q3Nff!x:;Q3O!uD'!x5<Q3P!sJ'!x03Q!x'+g!x'5Q3!uZ%!w~;g!w~;g!w~<!u35h!u3Fh!u3Ch!u39h!u3>h!u3;h!u39!z1GmQ2yfl!z19k!z11k!z1Yk!z1Ho!z1eOfj!w_Fk!w_Ck!w_9k!w_>k!w_;k!w_:!te5l!teCl!te9l!te>l!te;l!te7!yDGqQ2yfp!yD9o!yD1o!yDYo!yDHs!yDePfn!w9Co!w99o!w9>o!w9;o!w98!t?2p!t?9p!t?>p!t?;p!t?5!xPGuQ2yft!xP9s!xP1s!xPYs!xPHw!xP[!vk+r!vk9s!vk>s!vk;s!vk6!s{/t!s{>t!s{;t!s{3!wfGyQ2yfx!wf9w!wf1w!wfYw!wfH{!}8^3Rfv!vO>w!vO;w!vO4!s]/x!s];x!s]1!w+G}Q2yf|!w+9{!w+1{!w+Y{!w+Gp+01@!#5A^Qfz!v4;{!v41f{Q1Df}f|!uR$g03<aS3S!$1/-f~!$1$$!$0{%f}O9!sP%=fS3Tf~!ur$g00:@S3Uf~Q!$&t'_O2S3VQ1_!vf%3U!sp%Q1j!s7,!$8}/!s<-n!s<8!$6v's!s</!$5Z%Q1w!s<$g03?:S3Wg03@AS3X!$3<$f!~n&1=g02iDS3Y!v1$A!sD&0O1g00n?S3ZQ1@O1S3[O3O1S3\Q!sP++01A!xY$!sB%!#ts&31x!we$3p,3ROMf~!xF$!s$2!z;Fp+01CQ2yp+01B!zA8!tP$!zD0!s8'!zGU!s`&!zJIE!zJX!y]1!t?$!y`0!{L$!yc$Q3T!ul$!u4&U!uy%!yR0!s9$!yU2!sM%!yX6!s?&n!s?;!y^5!s?&!ya2Q3WQ!yW'!to%!yZ&Q!y-2D!y-4!y%/!uR&!y+6!uq+C!uq/C!uq5C!uq6C!uq;C!uq;C!uq;C!uqDC!uq;E!uqDC!uq5!{uJG!{u&F!{u<E!{u4E!{u\E!{uKI!{uYT!t3+!w='F!xW5F!xW6F!xW;F!xW;F!xW;F!xWDF!xW;H!xWDF!xW6!tH+G!ub5G!ub6G!ub;G!ub;G!ub;G!ubDG!ub;I!ubDG!ub3!{9JK!{9&J!{9<I!{94I!{9\I!{9KM!{9Y!w-$I!xH5J!xH6J!xH;J!xH;J!xH;J!xHDJ!xH;L!xHDJ!xH4!tF+K!uM6K!uM;K!uM;K!uM;K!uMDK!uM;M!uMDK!uM1!zmJO!zm&N!zm<M!zm4M!zm\M!zmKQ!zm^M!x36N!x3;N!x3;N!x3;N!x3DN!x3;P!x3DN!x31g03AT!#BC2O!#BC'+01Ng03BcS3]g03C>S3^!sTAO8!#Gg$DIS3_Q1V!sH'!sD&4!sD%ETS3`!sD<F]S3a!sD<GfS3b!sD'!vI+!$Tu%1SQ1}!u^'6g03I1S3c!sr,2zp!sG-4!u}'f=O3O9g01>IS3d!t',!$N'22Q2^O!$E^&3eO2S3fg0074S3gQ!s%'g007SS3h!sK%iO1S3jO1S3kQ1J!tH'5g03J:!vi3P!vi/OQ3]Q!w55!sJ1!w5$Q!w0+P!s?,4!s?$`!s?;a!s?;!vy'P!vy<OO1O6Q!vt+P!vt/O!vt0>O3O9Q!vo+P!vo7!$Ie%7O!$IY-3lO2S3mQ!vt-Q3kO1S3nO1S3oO1S3pO1S3qg03KIS3r!tK'5g03Lh!vS3Q!vS/P!vw9!sJ1!vw2Q!s?,!vw1!s?4a!s?;!vw'Q!vw<P!vw1Q!vw/P!vw0?!vw1Q!$Um62!$j7'S3sO2S3tQ3k!#5}%P!vH&N4!u|3R!u|/Q!vH9!sJ1!vH2R!s?,!vH1!s?4a!s?;!vH'R!vH<Q!vH1R!vH/Q!vH0@!vH1RQ2X!u}$U!sQ'5g03O>!uY3S!uY/R!u}9!sJ1!u}2!s?-!u}1!s?4a!s?;!u}'S!u}<R!u}1S!u}/R!u}0A!u}1S!$\679!yG,uO2S3v!vH$r!st'5g03PK!u|3T!u|/S!vH9!sJ1!vH2T!s?,!vH1!s?4a!s?;!vH'T!vH<S!vH1T!vH/S!vH0B!vH1T!#4b7b!vH,wO2S3xQ3q!#=e'!vG$Q!#Wa3U!u{/T!vG9!sJ1!vG2U!s?,!vG1!s?4a!s?;!vG'U!vG<T!vG1U!vG/T!vG0C!vG1U!vG42P!v@%yO1S3zO2S3{!yg$Q!sr'5g01=mS3|!#b7$!sl$O1Q1{!s|,WQ!zD$f0O5i241zpB0124f!#q3,fHO6!sV,VQ!zt+!#D2%5Q!t-&!tE$V!t-2XQ!tc$f0O5!t%&!#Dn,fJ!t%/WQ!u6+!t%'g03R]S3!v;$Wg03T=S3~Q2J!#>#%W!#Ec32Q1Cg03UNS40f0!#F5+X!sP2!sN&VkS41!sN%!#;$$Y!sN9XKS42Q3kg01LeS43Q1O!tT,!$9N1S44O2S45Q3~Q44O1S46g013dS47!$/v$4BS48Q44!$kb$49Q1{Q2BQ1{Q48Q!t&2[!t&3:O2!$zf&SQ2Eg01?KS4;!#=S$4<O2O2S4=O2Q48f0Q4=!#HR$0124Q!tN$Q!t>-f0!t@$8Q4:!tZ&>!s-$!sX=Q4>f0!sE'g011?S4?!sJ%!tA$!sR$PO2g03Y^!uY%Q2Fg00bmS4@Q3Hg00dMS4AO1g00e9S4BQ!s3&fUS4CQ1{!s3$g3S4D!s3&2i]g00h5S4E!sE'h`S4Fg00i?S4GQ4Gg00i_S4Hg00jcS4IQ!sQ&Q4FQ!sG$Q!sB$kGS4J!wJ%=JS4K!s1$0l2S4L!{#$NO2S4MQ10Q1:O1O3S4Ng01<cS4OQ!sI&IO2S4PO4g00m_S4QO7O6g00ok!tA,HO2S4Rg010Mf0f2Q4?Q3Bg0129S4SO2S4TQ2B!s9&Yf0f2O2Q4SO3dg013E!t4%f1O3O4S4Ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!wl&1PQ1IO3g02j!%/]%f0i287__arith!sR$8i297liafas!sc%9O3O6!x2$5!x2'Z?Q1OQ44Q2FQ!x,$!ws$Q!w{&Q!wv&Q!wq&Q!w?9Q!w:$Q4Pg00oDS4V!vj'OO2O4Q4QO7Q4RQ4U!uZ%!uN%!uE&1KQ1I!sP$f0!u+%!ty/6g03[K!|s$O6O4Q2BQ4B!#m2$4Wg01GRS4XQ3kQ45O2Q!s1&6O2O3Q42Q3qQ2JQ48!~X&!|x$!%+O';O1S4YO2S4ZO2!}81[!#34+!}T4\!|A'8Q4\Q4ZO2S4]!|~2!sd+\!sd3^!sX$!}4,!|h%]!|h&[!sD$g03\`!tM7Q4ZO3!u}+W!ue$qQ4[!up&qQ4\O2O3g03]Hp+01]!tQ$Q4^!sp$!#4v$5Q1Dg01FPS4_!sJ$Q2HQ3mO1S4`!sl'^!v^%1!se'O!#RC$^g!sW&!uT']!uT3a!u%%3Q1E!se&]Q4aO2O1g03`HQ!tA%_Q!t9+!sq+!$Da1S4bO2O3S4c!sn&^Q4bO2S4d!#8>+!sY4ef1f0!uW$Q4_Q4c!uP$tO1S4f!y0'e!uP%0Q4d!s3%2g03ad!t3&_!t^,_!#8s2S4g!tI,!sD2S4hf1!ul&0Q4gQ4h!uj&cB!tY$!um$a!um6`!so3i!to%!u#'!t@+!sO4j!v>%k!t@$!u4$`Q4iO2Q4jO2S4lQ!#<3-!sd2O1S4m!vK1k!vK$fO1S4n!vK'm!tZ$3}Q4l!s3%2g03da!t@,a!u?,a!#<C3!u1+!sA4S4o!tl0a!tl5p!vn'3}Q4oQ4pO2O1!|<$Cf8O2!|z$C!sC$!tZ'b!tZ,b!tZ=!sA5!tW/!$H442f8O3Q3|!t<3c!t<,c!w`3q!t?/!sD4r!tB2c!us5sO2Q1C!w`'!yU'e!yU6d!t+3t!yU:!sO4u!sO%!xZ'!t`/d!t`5vO2O3f0O2i2:1dpB012:f2f9f0O6!tv3d!tv,4q!t]14r!tD14s!s~$9O2!w%6dQ4tO2Q4uO2Q4v!v1&Ef0O1!tN+:f1O6Q1Ef:!|{$fB!ug,e!ug3w!#Qe%eO1!{-$fdS4xQ1KQ!s@1Q1H!s5,Q4wO2g01LHS4y!sO2O3Q4y!t>,f!t>1!sP&!$Gk$3BQ!t9%!sT+!$I>1S4z!sW&g!tR1gO1Q4z!#gMKm!#gM%!$D?,S4{Q!#gP&3BQ1Cf3g03gHS4|fA!t_,!$Cl1S4}O2fAn010!s#$20000S4~!#h1'4!$,F$!#h&K4}!#gl<!$Dj?S5!s3&!#go31!vp0!$H'02S51!va&h!x^&hc!zd0j!|\6i!~{3!|Y8!sL2S5!tt$3!|\;i!#3Z4O3S54f?Q52f5f4!#7&'54Q2YQ!sp%|!sE$!#6q%j=f@!tN,j!tN35f5!#9r%|f@Q55!#9q$1OLS56g01OmS57g01Q5S58!#NE%lg01R;S59!yL$g01S?S5:Q1{Q3DQ1{p,1S!s0%Q2M!s/&!#k`'!s5&n!s51p!s51u!s51!%?P&!s6'!u5'!s6'r!s62I!s/'!z[+!s6&J!s61!#C`'k!#AS$2S5;!sQ'U!sQ+HQ1{O1!%$y0!s$1g01S\S5<!s0$TcS5=Q3N!sf+P!s0+O!s0'1|!#T}%kO1O1O4g01WBS5>O4S5?O3S5@g01XFS5Ag01ZVS5B!#e]0!s%_qO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[Q3eQ3kQ!uGG!sX%\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO4S5hQ3DQ57Q5AQ5[Q3s!tH&!sM%iO4S5j!sH1lQ3q!tj&!sm%kO1S5lO4S5m!sP02W!u<,!sK%nO1S5oO4S5p!sP%g01]nS5qQ3Kg03kYS5rg01_hS5sQ4Yg02R`S5tQ1Og02ShS5uQ5i!tl$!uJ$v!#4l$wO2S5xQ!t#%y!t{1u!uE'!uv$zO4S5{!sH1w!uE&!vT%|O4S5}!sH1z!sj$vO4S5~Q3HQ57O1O3S60O3S6!s0$2O3S63O3S64O3S65O3S66g01:SS67!~n'Q3fQ!#pj'!{G$!s0'fL!#L^%!sB-!#V$&!s9%lO1!#V/+!#PU%1{!#PX2g00f7S68Q1{f1O2S69!#PbGg00m<S6:!t=$3O2S6;Q4OQ6;!#PeAi2;4__x!#>j$;S6<!u++f0!t|%1!s>$=f0!u=&mO1O1!#S=&<;!#S=%_de!#T5$<Q48!uz-4=O2g014bS6>!s=0!uw<Q!uh,g00gQS6?!#Wj9j?S6@!v19!#T+ClUS6A!v=,S6B!s[A6;Q4VQ4N!sV+CO7S6DQ3ZQ4GO1Q6DO8!w&;!vz'!#Ww$!%K0%f0O2S6FQ1Kf0!#\`$6G!#>u%!sE$!xj$HQ1Kf1!#\w$2S6I!#>:,;S6J!wZ/p+01iO2!#Up,<O3O6O8Q2tQ4WQ4W!#?R&?Q4WO1S6Kg01@ES6L!{C&mQ2HQ1ig01bYS6MQ!#;<$nQ!#;7~!#;7`l!#;71l!#;74l!#;7&6NQ!#;7-l!#;7HQ5<O3Q!#;,'l!#;,'l!#;,'l!#;,-l!#;,$Q5>O4S6OQ5[O2S6PQ3eO2O1Q3kO4g01AEQ4W!xo%Q!$Ks&g01AgS6Rf0O1Q6MQ6OQ5gO2O3O2i2=2bs!y\$=O2eQ!#@,+Q5?Q5hO4eQ56Q57Q5@Q5jQ65Q!#4`-!#w1,kO1!s0,fJ!#4`&!sB,!#4`'!v~'!#4`36<Q!~k%!sH$!~k-!~\-!sv+4=O2Q6>!s80!~W,!yl%4Ag01eYS6Sg01fES6T!v+%e0S6U!sJ$kO2S6VQ!s?$Q!s:&iO2S6W!s4'hO2S6XO3S6YO3g01fnS6ZO2!t,%Q6SQ!s{'hdS6[!s1%iM!tR$NO2S6\!so'jO2S6]O3S6^!t>1gQ3hO!}J$_Q!t8%`O3Q!t3%!#4n$!yE$!#7k+eYS6a!sg$!s+$!#aV%f2Q!#8%$!~-$bO4f!#aq'O4S6c!#8:'!#5K8Q!#5FWL!xF$5O2S6dQ6AQ!#8t%WO2S6e!#5#'f!#5WAeQ6A!sr'9O2S6g!sa+hO7!#5_+!u/m!tA%!#7J,i!#7JC6Ag01<@S6j!up$MQ6eO3S6k!si+l!ty/DO8!#7\Bi2>4__x!#Me$>S6m!vY$!#7m&25!#7N$nQ1Hf1!v6&o!#7m&f2!sD%p!sD%1SQ1N!xg%qO2S6rO2S6s!#8@+!s@$tQ1Kf2!#8@%!#8='!#8C'!s+$>S6uf0!#6',!}B+p+01_p+01hO4!#8XD6KQ!#8K2Q6PQ3s!#4Z'Q!#4N+Q!#4I0i!#4I$!#4C;j!#4C0mQ64!#4C/mQ3q!#KZ,5;fK!#fc&!#Kr-!#r=,Q4;!#IJ$6!#Da$6wO2O2!uLMl!uL%q!uL?l!uLBm!uL1pQ63!uL/!$'u-!u4$!s0'fI!#6i&!sB,!#6i'!#:-&!#6i<Up!#6i;!sv+!#6i'!s8-!sn%p-0p-0!zv'{!#5k1Q6[!s+$\Q6VO3!s:'WQ6`O3S6x!#5;3!#C,+!#5453Q6bO4S6yf1!s@58Q1{f3O2S6zO4O4S6{!#5DXg020WS6|!sB7f5O6S6}Q6hO7S6~!#4DY!#D;E!#6E+aO2S70!#3g&71!#5b[!uH:6O6S72!t_A70!t_$!#5='73O7S74!#5@1!#5BB!#5:$i2?4__x!zI%?i2@4__p!#J>$@i2A4__p!|/%A!yo31Gf3Q6oO2S75Q1GQ6HQ1Hf1!xb$76O2Q1Gf6Q1Hf4!#5b%!s?$7O2S78O2S79!#5b+!s@$:Q1Kf3!#5b8!#5h1!s+$?!s+$@!s+$Af0!%oG1!#@>'2Q26!s5,!sI/!|v'p!#6E&gp+01hO8!#6J[2W!#6JEo!#3|Ap!#3|0yQ62g01c]S7;!$%Z%4}O2S7<Q4Z!#z=hQ4VQ4K!s2$MQ1<O3S7=!#z>H4ZO2S7>!#zA0S7?!$I{%H!sJ$8Q!tz$O2S7!%pl%7@!#x>$2!#5~%!#`T'!$}s02S7A!z$$K!$'Z%!sj$B!#5x,!vd%!$'5&!sT'!#6C/2!#6c/!#5m+!#Q=2!#56$bf1Q6zO4S7C!#4]B!#TNAnaS7DQ!#3E%!#3B$!%ex%2S7EO3S7FQ4V!sA'1!sA+G!~4+H!~/+7H!~'I!}{%!u[,1KQ2Jf0f1O2f2!wA%2Jf1f2O2S7!},$!|j;!va+n!|B1R!s:&f5!#?Y0!xT$A!wh$Q6>!s1%!#:-'Q!#:';V!#:43WO3S7J!s='_!s@-XO3S7K!#Ng%!#:D@b!#:/'6zf3!#HA,7LO4!#HCY6}!x`B1;]S7M!tC$!xB%4O2S7NQ!#Es'!xd%OO3Q6A!|~-0Q1dO1O3S7P!xi&!#H-x7E!#H-/!#;:F7O!t`+S7Q!tcC!#3l@M!sw$!#YH&!sr,!#ZqW!sr$F!u@H!|u%!#5#'O7S7R!#;eL!|`%!#;U$!#;D41HQ1if2!#:~%!}u$SO!&+4%7TO2Q6s!sJ$Nf4!#[3,Q2Jf3f!y4$U!#5f%U!#5f%!#;=Lf0Q1o!$Z^,!}Y5p+01dp+01ip,3PV2O7!#:v2!#9E%7AO2g03lKS7VQ7A!}m3!}j3]!#D[$7W!};F!}0-X!}-[!#A^84O6S7Y!{XHg!|eL!{J/!#T%\m!$H\,!s%F2<O1!s$?S7ZO1S7[O2!{\T!$8}%MQ!si%\!$9,'O7!{gP@S7]!{d-Gf2!#D#%^Q!#R1'7[Q2Jf2!#CR$_!{>&_Q!tC$2!{8@@S7`f0Q26!{+;`!{+$O5!z~02O6i2B1H!s5$B!#?<%!#L}'O2eQ1KQ6MQ5?Q5xO2!s1'oO2!#BR5y!#BR0{Q61!#Qv/!$I/0!$IX,E!#OP&!sB,!#OP'!sK+!#OP'S7a!#OS2!$J''!#OS/S7bQ48!s|-4=O2S7cQ6>!s;0!#juF!#\Kt!&'f&2S7d!#ZR07e!#9MF!|6&=!zM+S7fO7S7g!#j~N7h!zJ%Q!&8~+f0O2S7iQ1Hf0!t,$S7jO2S7kQ!#jj17l!wA/p+01^!#jjF!#Vj:u!#IlEz!#IlA{!z@1}Q60!z@0!$Tu/!s/+fG!z>'!s@+!z=+!sI'!z<-m!z<3!$Um&!z;2n!z;$!sy'6wO2S7o!z:$!s:,!#Vl5!#8x2^Q6Y!#C2B!#V0&1!#dh4!#9=&2!#9=-pO4O4S7q!{Dw7!#d^,2SO2S7r!#6k&7YO7S7s!#UBZ!#Dj@Q!#De%;!#DZ,r!#Fe$AQ!#DD,S7t!#Bbe!}d-u!#;5B!#u~H!#B;'S7v!#9P$!#9RN!s+$AS7w!#V_0!~701O2S7x!#K~$yQ1Gf!&Ah%f1Q6q!#BP%O2S7z!#BM%!$zw%!#VR&!#B;K!#VL%S7{f0Q1qQ2!#6m-!{c'p+0!$^Q$bp,3HD!#B75!#3ALw!#c,E|!#3AA}!#3A0!$%#'!#3F/!$[f0!s0,fD!#3H&Q!#:`4Q!#:`5|!#3J2Q!#:`9}Q48!s|-!#:`$~Q6>!s;0!#:`~!#:`66!#:P180!#:PF!#od+81!#mi1!#:EA82!{4,25f0O2S83!#:@%9O2S84O2!#:=285!vv/p+01_!#:=^z!#:=Ev!yzB~O4eg01j6S8!z#&O2O6!s$1g01jWS87!s_/!$0d%hQ66O3O4S88eQ88g01k^S89!sB$!t7'mQ6OO3!sX'~!s/'!$1P'!$1{'!$2N'!$3X%Q!$43+!$4f'h!$1l+!s$%S8:!s1,;f0O4Q!tx+mQ6OQ8;O4S8<eQ8<g01llS8=!vH$=!$B-&Q2GO2S8>!&;X9!sJ&IO2S8?Q2NO3S8@!sG6RO2S8AQ2YO3S8B!sG6\O2S8C!&A7$8D!sG6`O2S8EQ2bO3S8F!sG6dO2S8GQ2eO3S8H!sG6gO2S8IQ2jO3S8J!sG6lO2S8KQ2oO3S8L!sG6rO2S8MQ2sO3S8NQ4@O2S8OO2S8PO2S8QO2S8!u`$SO2S8TO2S8UO2p+01WQ8=Q8@Q8Up+01S!s4$BQ8Tp+01O!s4$DQ8Sp+01K!s4$FQ8Rp+01G!s4$HQ8Qp+01C!s4$JQ8Pf~!s1$LQ8Ofz!s1$NQ4@fyQ2FO4!s$3!u@,!x6$Q!$-v'o!$-v~!$-vamO!$-v0!s6,!#v;'mO!$-v$Q!$-s-!sN$!$-sS!s\$P!s0+O!s0'!$-s'mO!$-s,8VQ5[O2!{s18?!vz&8VQ5BQ5\O1S8W!sL4A!sL+g01YNS8XQ5[g01a0S8YQ2WO1O2S8Z!s^4C!t+-v!sD4E!sD,8YQ2aO1S8!tp5G!sL01NO1S8\!sL4I!sr1iO1S8]!sL4K!sL-XQ5v!sR$n!u4%^!sT4M!tH1!&RI'8_!sQ&4@O2!s$3S8`eQ8`eg01mGS8aQ8V!zt%3Dg01nOS8b!#bb$noS8cO2S8dg0207S8eQ1{Q8cQ2EQ5[O4Q3DQ8dQ!s=+1NQ8W!s=52QQ8Z!s=6[Q5v!s=6_Q8!t&62cQ8\!s=6fQ8]!s=6kQ8^!s=6qQ8_O4Q3HQ8d!{/7S8fO3S8geQ8gQ8=Q1GQ1hQ!%?t&M!#Z&P!s%V7ZO1S8hO1!s$_S8!yr$jO2S8kO2S8l!u>$!#ag'MO2S8mQ1KQ2MQ!sM%nO2S8o!sM0!&n0,8pQ!%B[-!sY%qO2S8r!sY'oQ!%Bd-!sH%sO2S8t!sH'qQ!%Bm-!sH%uO2S8v!sH'vQ!%Bv-!sH%wO2S8x!sH'!&j5$!#5W'!sI%yO2S8z!u21!#rT,8{!s[$!#Eg+!&`7$7!vH%|O2S8}O2S8~!sh1!#YA'2S90!sh$r!sh2!&zt$9!sH$2O2S93!sh1IO2S94Q!$pJ%!#X4'95O2S96!sR1!#]7&O2S9!#ue$!s8'Q!t/%8O2S99!s[1J!s[-:!s[$!s8'Q1MQ8hO1S9;O2S9<O2S9=!sc0!#8;'n!#8;%S9>O2S9?Q1KQ9>!{R&8i!uZ%@O2S9AO2S9B!tQ1U!tQ-C!tQ$U!u-1DO2S9E!#=i$9FO2S9GO2S9HO2S9!v?$JO2S9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9QO2!}B$hQ8k!#gv/!#I[k6B!#g@:3O6S9RO7S9S!#Hw+B!#QHG@S9T!#Q9&GQ6Ff!v/$UQ6H!#P>3@S9V!$#[%i!#3q7!&`v'U!~K49W!#m;&9Xp,1Sp+01hO3S9Y!#I[-!vVy9R!#W1I!#`3$9WO2O3S9Z!#W1/S9[O7S9\!v~+!#U{E!sv%!~^$9]!sn+^!w^K_!w^+f1!#UR%0Q!vg-`O2S9a!$Lo$!t3%b!wz7cf0Q1h!w;0d!#Mp/4Q8=Q8oQ9Q!s/$mQ8n!wOy!#e>F_!#lb$!#wZ+9R!#Q4,!#uzFD!x<02!}g$eO3S9f!#\D&!wFJg!{~,1HQ1_f0O2f!$jt&IQ2Jf1!t,&h!$#<5@S9if0Q1g!&z:$+01iO3!{S~!{SJ!#{+%!#|f5!s]@9fQ4VQ!{++!vaKj!{%1f0!#]M%Q1KQ9h!zt$!vW7kf0Q1`!vW;!zo&rQ9P!s/$pQ8q!zo~!zo<PQ4V!zg;!#6|Ll!y|-K!$XE%!y|$!#7$8mf0Q1m!#@u'p+01g!yn:!#ht;7JQ!$N[5S9n!vP,!$M~Z6f!#g^$9o!#g^~!{+$k!#gS3!tA+9^!#efW9p!#ef26nf2O2S9qQ7z!$K>$!zq,S9r!#e%A9sf0Q1lQ2:!#C`-!x$-b!x,%6!{D6tQ9OQ8=Q1oQ8s!#ah^!#ih-!zSDS9t!up$HQ1Nf0!zC4S9uf0!#Gg'!$&B%!#`5/S9v!z>6!yp/!#oi17pO4!#c{|!$0K+7Y!$EM\!#o1TNO3!z\uwQ!yg%o!yg2n!yg2f!yg8vQ9N!yg$qQ8u!yg&9tQ!x@%!#lU&!#lK$!x@2x!x@A!#tGD!#sKD!#rD,!v<[y!tn07yQ!}UEz!#oXAap+01e!vl8xQ9M!vl$vQ8!#xf%Q9TQ!#GG+!#P1+2L!#C8'!#^e+p+01d!#>N~!#>NJ!z{+9e!zpA!#:lH|!#F26!ux+O2Q!#Ez8}f0Q1v!v<?!w>&zQ9L!w>$yQ8y!w>221!#S|+p+01c!#;^C1!$B@@]Q6xO3S9~!$U:H!s+08Q1{f4O2f4!#}a+!s22!#5a04Q6bO4O4!#~U3!sO6z!#fY%!$H=]Q!$BV/bO2S:0!s4'9O2S:1!x}%!#~Y%KO2S:!%Gh'!#6FX!#I3E:1!#7V'2!t6E!swG0!u&a!#Sw97O6S:3!|hJ:2O3Q4V!#8Z=!$B9Pi2C4__x4!s4$C!#5\/:4!{F6!}=%2f3!#L,&!#Xg%f4O2S:5f5O2Q:5Q1Gf8Q1KQ1i!$BI$!#Hy+f4!#Hx0!$#9B!$BN$C!#6k/:6f0Q1yQ2AQ2@Q2?Q20!}d1^p!$VR&`!}s%:!~]6~Q9!#p1${Q8}!#6/x80!#I@Y:7!#I@+83!#I9<:8f0!#=X/p+01b!#8Z~!#8Z,!#}b/!#WiL|!$A=+!v'J9!#8W-8!ye$Kf1!sp$!v27:!$@\1!v26!xq%93Q9J!s/$0Q92!vFy7e!xq[;!xq,7i!xq><f0!#?]/p+01a!xq~!xq/7f!xqW91!$?a+:=!v-K>!xt/7j!xt'91!xt9?f0Q2;!v5@!xt&6Q9I!s/$4Q95g03mW!#5@$g03nE!s1+o:O3Q1IO4Q4?g03o_g040EO2O4S:@!se$9Q9H!s/$7Q98!#S@?x!#>A;!#S2C!#Rk\iQ6}!zG2!#GBU:!$hW09qQ1GQ6pf4O2Q6t!#7q?!#7e'B!#FW%Rp+020O1Q1TO2!#KO1!sB'!#KP'k!#Gb0!#P$A!#VrZ7YQ!$|O]6}Q!${:/:=!w&W!#KC0^!$<^$6r!{W%2!{W1!w->f!$kZ620O1O2S:C!$OV5!w5?!|9&=Q9G!s/$:Q9<!#Kq2!#qE%!x@%PO2!s5,p+01l!#4A~!#4A,6C!#4AW;!#:4SD!#4>-!%8]$Kf1!sp$!#4>6E!wV&I!v5,!vAB!w:&BQ9F!s/$?Q9AQ7;!#tu/Q7?O3S:FQ1GQ!#ty'!$BN$S:G!wh5!#u\&21O!#u\%:H!$-y$:Hf2!tN1!s+$BQ9?eQ:FQ!st'!#9<vv!wyX@!wyTI!wy/1K!$o:%!x$+@!x$9J!x$+:H!vG@Ae!wy&EQ4!#8a$CQ9D!#U$5U!|5+!}J,!s<,p+01j!#P~<!~z,1!$OZ7!%#+>!$~CD!$}\Z72Q!$||]:3Q73O7S:K!#6:1!#L:N!#6B-i2D4__p!$G]$D!vW675Q1Gf5Q!${q&7Q78!xw%3!#}_$:L!#KdK!#6o%!s+$Df0Q:C!#~l-!xM&!${M&!xf%!#6x+U!#6x2j!#6}$9!~i2!$<>6!$<H0!#NJ&g021;S:!$<J%20!$<J~!$<Jan!$<J1!s6,9>Q!$<;-n!$<;Wn!$<;'n!$<;'n!$<;-nO1O1S:N!$<>&:OQ5ZO2S:P!#s^$:PQ8j!#3$$!$+3,:MQ:OQ5\O2S:Q!sO&Q!sO>]O2S:R!sO&R!sO>^O2S:S!sO&S!sO>_O2S:T!sO&T!sO>`O2S:!$oM%:U!sO>aO2S:V!sO&V!sO>bO2S:W!sO&W!#O5$!sO8cO2S:X!sO&X!#Ik$!sO8dO2S:Y!sO&!$=&+!sT:eO2S:Z!sT&Z!s}>fO2S:[!sO&[!#=x$!sO8kO2S:\!sO&\!#9N$!sO8nO2S:]!sO&]!tI'!$>o6!s$,S:^eQ:^eg022?S:_Q:OQ3DQ8bg023HS:`Q1{O2S:aQ8eQ!s4$Q5ZQ8jO4S:bQ3DQ!s@0\!s@&c!s@4]!s@&d!s@4^!s@&e!s@4_!s@&f!s@4`!s@&g!s@4a!s@&h!s@4bQ8|O4S:i!s@4cQ91O4S:j!s@4d!x\+4S:k!sE4e!s_&l!s@4fQ9;O4S:m!s@4kQ9@O4S:n!s@4n!st&oQ3HQ:aO1S:p!#3S>S:qO2S:reQ:rQ8=Q1!$'E'I!#3i'20!#3i&!s0%O!#80'!#3i%20!#3i$sQ3hf0O6S:t!yW&tQ1MQ23O1S:uO!$^^$123S:!$=t$!t:O:s!%La&!t0%w!t0&w!$lS$!t$+x!t$Xi!s{%y!s{&y!s{2z!s{Xj!s{%{!s{&{Q!uz1|!$;F$:}O2S:~O2Q1{g023gS;0!t',f0!$Y$%3!tN/g025?S;1!sN1S;!#Cm$Q;2!t90eQ:veQ8=Q:xQ:~!t5%6QS;3!u0,!t5;19AS;4!sN1S;5!t5&5!vE0eQ:x!t5%zQ:}Q1{Q;3!v0,!t09Q;4!sI1S;6!t'&6!t'3z!t'%|!#}p%;0Q:s!s|;1!sB&S;7!su&7!v13|e!#?U,!xN2g027iS;8!#?D%2!#?D~!#?D`!z5%!#?D+!s6-!#Lu'0O!$Th4!sN%!#?SR!{U>!#?D&;9!~c%3S;:!wA&:!wA0!|Y3;8Q;9!~:-3S;;!s_&;!xq0!s_:i!sZ%<!sZ&<!sZGj!sZ%=!sZ&=!to1!#;3+S;>eQ;>eg028nS;?!x~&1!#ED~!#EDao!x~1!s6-!$IS'o!#Ru&;@!y%/!sQ%!y%ES;A!#EY1o!y+'!s0%O!s0'!#EY'oO1O1O4S;B!y;$Q!#:T13hQ:u!s=6!y&%Q2=!sB6i!s=9j!sp%!#;;+S;CO2S;DeQ;DQ8=g02:7S;E!$em$21Q;9Q8eg02;?S;FQ3Bg02<ES;G!%qZ%!$HA4!+1{1;HO3S;IQ3KO4S;JO4S;KQ1GQ!t13Q!t+$Q!t#&l!t#&3y!sk%LO3S;MQ4SO4S;NO4S;O!skEsQ3eO3S;P!s^&QO4S;R!s^Ee!uL-1!&ei-;SO3S;T!su&UO4S;V!suD2WQ!uz%W!s^&XO4S;Y!#:{$;!y}$[O2S;\!$Nn%!}>$3{O2S;]!s4$!$LJ$;HO2!zT&^!#Y{a!$NS,!$F>F!$KT03!%%|$!#YjO;!$JX&9U!uV&1if1!sq%!#Yd6;`f0Q!$NV+jO3S;a!#XY7!uwZ!$MLI!uq2;HO2S;b!$-U%!$|_';c!u}Kd!u}'a!xG%f1!xE/e!v$7ff!$MC-!v$$g!#Uk1!#7c'1iQ6MQ;9!%o&$;h!w#&!t:%Q;h!t;/iO2eg02=KS;jQ;9Q;IO2eQ3Bp-0g02>PS;k!{+'JO3S;lg02>mS;m!{P-g02@1S;n!sO0oO4Q!sy&oO2!&5~,101eQ;KeQ8=Q;OQ;\Q!$a`%!{W%m!tw'!{T%L!tx&O2S;p!sM&3l!s>$S;qQ!&PR%2@NS;r!ta+4`!$}]$4!}^$sO!#wu%Q1!$XCp9[O7S;!%+6,!$,u[!|j3lO2S;uO3S;v!yt+w!zbQ!v?$x!zb2!}`ES;yQ!#>G$6FQ9`O2S;z!yp/f1!tl&{O2S;|!z~,!wo,!z}/S;}f0!zt,2S;~!}v08=Q;qQ;!$Dw&!wd3!%XKO;uQ6AQ;x!$0g&!u^:Q;q!%X21<0g02AnS<1!yX+!%i\$!#6]k;w!~yJ<2!#5x+;|!~g6<3Q!#5Y~!#5YA;v!$Wd&EO2S<4O3S<5!yx1!u^J6!#5Y1Q;!s{%!yZ$!un77Q!#5G0!un%g02C=S<8g02ChS<!#GF'Q3q!#3N%!+Q5%!u#%:g02DBS<;!#A=%<9Q4;Q1Hg02DgS<<!se+!s]'!%o?$!$hM+<=!y-$E!s?&!s|%>O<!zxa!%:K$<4!zxC<:!zx'!%ZP%9S<?Q1!#6=&3mg02EIS<@Q1<f0O2S<A!#I0$<AQ1iQ3mQ6vO2S<BO2O2S<CfUf1g02F3S<D!sj+Q!se%!ud$!uU$F!sh$EQ<BO2S<!&-i%!s<+!s~%2E!#J#%<Hg02FZS<IQ<FQ<!sO41{f0!#Q?%2EO1S<JO2S<KO2g02GiS<LQ<FO1Q<;!w>$!$n;$!sY,!s4$!x#$LQ1K!+i%$O1i2E1y!sH$E!sN%S<M!u#$!wm'!u>%NQ<BQ<Kg02HGS<O!t/'!s%/i!t;0!s19i!sS&!t%$g02H!%yO%g02IPQ1i!td&4O2i2F1m!s]$Fi2G1n!s1$GS<PQ3mQ3m!tk&3mO2Q6vQ<Jg02J4S<Q!z[&!t5&;!za$!tZ8:`!%vx&;f0O!%dN&3S<R!zd&<>O<OBO<O6f0O4S<SQ<Hg00bES<TQ1NQ1eO2S<UQ!$pt%NO2S<V!#8:&e!yR%1IQ1f!}J-000S<W!sK'!sY$X!}@$0cIS<Y!s}%f1O3pB0000i2H2Ha!tg$HS<ZQ!sS$!sd'!s~/!sF$[Q!tg&OO2S<\Q!t\,O!t\,P!t\3]!s|&!tL&O!tL,!tF'^!tF1P!tF3_g040kS<!&b3%27O!#Oa%<a!#@#&!s>'!#3^%!%jO%<b!s4'!#VD&9!sa+c!tv3d!uT&4YO2S<e!uT,4YO2Q7>!sT1f!uL04Y!uL5g!sH'b!uD1!%Me$!#8]4!%ZW[!#<f@vQ6AQ7E!#4l'!#5A?EQ4VQ<5!$EH4!tIW!$g[%!tIO9Z!tI+S<i!#yIH!}D'!#A=$if0!#A:$<j!$F5$Kf1Q1iQ<j!#5]'!sQ%!%kd$!&+E%if1!$qx$2O2S<k!#;%3>f0!#6x%:O2p,1Sf8O3S<l!#8>$i2I9__sat593!#~K$Ii2J!s9+!#8\$JS<mi2K!s<+!uF%Ki2L!s9+!uS%Li2M!s9+!%Fp$Mi2N!s9+!#<Q$Ni2O!s9+!#yx$Oi2P3Hx!#9{$PO2i2Q2Hx!vC$Q!#4&$O8!#yx2!#K:%!vP%n!#KM/!#Db+Q1GQ!#IE&Q!#I@,2HQ<nO1g02ANS<oQ2JQ;L!&+@%S<p!#IZ%O2O2eQ!#KZ/Q;MO4!#L7%Q!#L2+NO3S<q!sQ3n!sE0r!#L$'<r!#L$5O!#L$$RQ;[!#L$0t!uR%3f!#Kw&<!%_6&!#W$$2S<t!uX54f!%CU$4SO3S<u!#Kr`!#KSwsO2S<vO3S<w!#KS&<x!#KSO!us%yO3S<z!#KVR<!}1$!#KK4!td$|O2S<}!}L&1!t6&~!#KN6=0Q!#KA4<tQ<u!#KAf<vQ6AQ<y!#CGCt!#KA1=1Q!#K<-tQ3k!#K<l<x!#H\I=!#K<,<}!#HL5=!#K<~!#K<C<w!$|s&MQ17O1S=4O2S=5O3S=6!#KDV=7!#KD2<|Q=4!#KD<=8!#KD7Q<8Q!#K:-k!#K:0!tu%9Q!#K53Q!#K05<=Q3kQ=!&{7&!sb%:!#Jxh=5!zWC=9!#Jx3=;!#Jx,tQ!#Ji1tQ4<O2S=!'0:$==fUf1Q!#Jd+t!#HB$=>!#Is%=!sS$?!#87$!s<+!so%=!'7S%S=@Q<IQ=>Q=?!sJ3!#Fs,=4O1S=AO2S=BO2Q<LQ=>!#JP?!#J''<NQ=<Q=BQ!#Is^<P!}]$t!#I4&tO2Q4<Q=AQ!#I/M<R!x[&=:O<S=C!#Hr,=DQ=@Q<UQ<WQ<ZQ<[Q<\Q<]Q<^Q<_Q<aQ<dQ<eQ<fQ<gQ!#Cp~!#Cp5<w!#BMS=6!#Cp4!#BU]sO2S=E!#BU/=E!yX+Q!#B66Q!#Az&!s+$I!s+$JS=F!s/$K!s+$L!s+$M!s+$N!s+$O!s+$P!#Mh%!#@jC!te$G!#@j-3eO2S=H!#@m,!#>;62HQ=!v0$oQ2JQ3e!&HP%S=I!#@h>P!#@h6QO3S=J!#@h;!sE$K!#@h'=K!#@h5R!#@h$VQ;Z!#@h0fO!#ej/S!#ej+=L!~P'e!s>$S=M!#@q5n!#@q,=N!#@q~!#@qI<z!#@X&=O!#e,P!uZ$P!#e,T=QQ!#@U1<~O2S=R!#@K'!vu-!#@H0S!#@H5=MQ=N!#@HgyQ6AQ=P!#8oCM!#@H2T!#@H/f!#@Ho=O!#=`JU!#@H+=R!#=P6V!#@H~!#@HCzQ!#@5$W!#@5WX!#@53~!#@5@Y!#@52!#=[/f!#=[2f!#=[%!~&&[!#=[1f!#=[%\!#=[&ZO2S=]!#=[%\!#=7,f!#=[,^Q<IQ=\Q=]!sJ4AO2S=_!#=K%\!#=KLZQ=_!#=Kcf!uf$!#=K$f!#=K'!#<j0`Q=^!#<j~!#<j^z!#<jTW!#<joeO2S=a!#<j0a!#<jWb!s/$!#<jb=H!#VK/S!#VK/!#9~62HQ=H!#<\';S!&kb%S=c!#<\>T!#<\6UO3S=d!#<\;!sE$e!#<\+e!#<\5V!#<\$Y!$Z}%!uM+2XO2Q;^!u=%1H!$+f%2S=f!uH6Y!#<H-g!#V;~!#V;X2WO2S=hO3S=i!#<a'jQ;c!#5[DQ!#UM6!sv%kO2S=lQ;e!#5\0!#;n6fQ=g!#;nf=hQ6AQ;b!#;nCf!#;n0!#;k-!&a[$!#;klj!#9>H!#;h,l!#9'4!#;e~!#;eB=i!#;e%m!#;eU!#;b2=k!#;b>!#;_>2X!#;_12X!#;_%nO2O2!#;\02X!#;\%o!#;\&nO2S=p!#3}%o!#;8+2X!#;\,qQ<IQ=oQ=p!sJ4AO2S=r!#;\%o!#;\LnQ=r!#;\b2X!uc$!#zk$X!#;\7Q=q!#;Y~!#;Y]=i!#;YTm!#;Yn!#4<$s!#;Y0s!#;YU!s+$!#QBh!tb%tO2Q;i!zR&f!#;Q8t!#;Q+H!&c5%!#;N>W!#;N6XO3!#;K;XO3S=u!#;K+u!#;K5Y!$P'-O4g02JYS=v!sw/3DQ8b!sz%O2S=wQ;JQ3DQ=wQ;N!s/'Q!s/'U!s/'XQ3HQ=wO1S=x!$Gy,=yO4S=zeQ=zg02KbS={p,2fxQ1Vg02LnS=|Q5cQ3DQ3BQ3KQ3HQ3BO1O3S=}Q3DQ1?Q8cO1g02NBS=~Q5g!$Im%!s>%Q=~Q5i!s95l!s95o!s95z!s95|!s95v!$J\%!s9%!$Ja2S>0Q8fQ:qQ=yp+023!se$!$SS~!$SSV1O!$MS/!s6-:H!s?'U!s?+!$MAE>1Q5<!$SE+!s]$P!s0+O!s0'!$_/'!$HX$4S>2Q5>Q2x!'O=$22Q2zg02OGS>3Q8YQ2{O1S>!%zg$cQ5B!#ff%!s4+!'+J%!s9'8W!sB-j!sP0k!s40n!s40o!s40p!s4,[!s=,5C!s=,v!s/'w!tF'XQ8XQ5|g01[^S>5Q5z!$3z,>6O2S>7Q8YQ3!'r<$!s\+5uQ>7g041\Q5sQ4YQ8XQ!se&OO2!ux$m!%ty$>8!sr%9O2!t%$cO1S>:O2S>;!sO+17O1S><!t1->6!s/';!s/'9!uJ-K!uo/5L!s40M!vt,Z!uo38!v7'8\!s/']!s/'^!s/'_!ss-U!t%0V!s40W!s40X!s40YO!z=$!|w$3!s$aS>=Q3Dg02U0S>>g02V6S>?!'GO,w!$Sl$>>Q!s=%!'I|%tQ1OQ5uQ5g!&/H$2!sM3s!sd9!'Hv$uQ5l!s^%4Q3HQ>>!u?'S>@O3S>AQ3gQ5nO1S>BQ!$U:$!$m@'!$m/'!$lv'!$le'!$lT'!$lC'!$l2'!$ky'!$kh'!$kR'!$kA'!$k0'!$jw':oQ!$V`2hQ9@!$WR<!sB8i!s=9j!s=9k!s=9n!s=9o!s=9p!s=9q!s=85C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=%!$s'@!s$cS>CQ3DQ;FQ;I!s/'M!s/'P!s/'T!s/'WQ3HQ;F!#52+S>DO3Q3H!#BO%;FO2O1S>EQ>DQ3DQ8b!s%'cQ1{O2S>FQ:`O2S>GQ8cO2S>HQ8eQ!s4$!s/$FQ:`Q8e!sV%!$`w$O4!#WX$!&92&!sYEwO4!$T<$5|!sYKu!t4+z!sYJ2W!sY+o!t4Kl!tg+l!sYKs!t4+i!sYKe!sY+gO!#7j$H!#Cz4IO9S>JQ8;Q4?!$~M$W<S>KQ4B!&Lg$2S>L!t-$!s9+Q!sU$O4S>M!'rK$>Lg02XES>NQ1VQ!#G,$4SQ=}Q>0g02YFS>OQ2x!#E3$g02ZRS>PQ1{Q>1O2Q=yO5Q!&M}&8Q>MO3dQ4Tg02[2S>QQ16f0O1Q16!'iC&2BQ16f2O1f1f0!&Q?'<@f3f2O2!s/%!'fG$>!#lE%!sI,!%[4$!s/$0O2!sc&6f3O1!sA$!'i^%S>SQ>R!sB&4O1!t$$!sB&g02[Pf2!tJ%f0n20!#K_&12!s-%0i2R2b!#N1$Ri2S2b!'4w$S!s+$GS>TQ!uM4>SpB112R!s+$!s2%GS>Uf0Q1<Q2yQ2HQ2xO1S>V!#Sx&x!'vg%{!$=Q$Q2y!uO$Q1<Q>VO2O3d!$&m%BS>Wf4f3!u&&L!'nm+1Gg02\4S>X!$pC%4!$vC~!$vCa2!s?,J!s61!$F}'2O!$vC5!sN$!$vCS!s\$P!s0+O!s0'!#I|'2!#I|$!$vO$>Yg02]9S>ZQ>JO1S>[!zW$1GQ3A!#SG%!,m3$2^=S>\g02_EQ8fg02`MO2S>]Q>[O2O2Q3KO3S>^Q!&S,&!'IC%>_!&S9$26f!'qD3!x4%aPS>!+@{%23Q>YQ>JO4!'t2324!#Ks%3!'t2%!+}%%0!&Jk%!u>$bTS>a!u>&bO2O1g02cVS>cQ>Y!sb$g02d]S>d!sJ&eO!st%!,0G&!{L$2!'um-1GQ!yy+5!yy~!yyc3!yy23!yy53!yy73!yyX3!yy+3!yy+3!yy/3!yy0fQ!yl0!y;+!y2+7!yA%gO3S>h!y82Q!y3+4Q>f!y3:5!y3&4!x=$S>i!y65fQ!y%%Q>cQ>f!sv&!xo9!'{\H27!tC&6!tC&j!+d-04|f!'y>+25O!'=-0>kO2S>l!#oV%EQ>lO!'{?O>kO1!'{?929!vm%mO!+d0R!{W27!{W~!{Wc5!{W25!{W55!{W75!{WX5!{W+5!{W+5!{W/5!{W0n!{W=!w\3!{H06Q>n!{H/>j!{-5n!{-/n!s\&!{-3!x508!x5~!x5c6!x526!x556!x576!x5X6!x5+6!x5+6!x5/6!x50oQ>[!+8>$!x51!|w+:!#:r7!x>,7Q>o!#4`98!#3C%7!#:m01!xU'o!xU/o!ss&!xU1!#4UI;!t8&:!#4U%p!#4U3O!#4U+9!#4U2qO2S>r!#4U+r!#4UQq!#4U<=!#4U$s!#4US!{@+:!{@~!{@c8!{@28!{@58!{@78!{@X8!{@+8!{@+8!{@/8!{@0tQ>[f3!{@52Cf6!w\%uQ!w_3!{@0:!wH&;!wH~!wHc9!wH2!s6,<c!w909!w9X9!w9+9!w9+9!w9/9!w90v!#8#/p!~P+4!~P'v!~P/v!w'%!~P3!wu5!#Aq%w!|b&>!s5%x!x%>;!x%&<!x%~!x%c:!x%2!s6,!|K+:!|K7:!x8X:!x8+:!x8+:!x8/:!x80y!#7y9<!#6g%;!#7y05!xO'y!xO/!sP&!xO0!#7wI?!t6&>!#7w%z!#7w3S!#7w+=!#7w2{O2S>|!#7w+|!#7wQ{!#7w<Af!+Ag=!#7t;!{72!#F;%}!sz&@!#<QA>!{4&?!{4~!{4c=!{42=!{45=!{47=!{4X=!{4+=!{4+=!{4/=!{40~!#4F/z!zu+8!zu'~!zu/~!w:%!zu1!wV/!%KK&@!wV~!wVc>!wV2>!wV5>!wV7>!wVX>!wV+>!wV+>!wV/>!wV/?0!#3d9@!~T&?!#3d09!wm&?0!wm-?0!sP%!wm-!#3bI!,P0%2!,P0$S?1!#3b3W!#3b+A!#3b1?2O2S?3!#3b'?3!#3bP?!,79<2!,P2X!zU+A!zU&B!zU~!zUc@!zU2@!zU5@!zU&S?4!zX0@!zXX@!zX+@!zX+@!zX/@!zX05!zX/?1!zA+<!zA&!w$%C!w$~!w$cA!w$2A!w$5A!w$+6!w$0A!w$XA!w$+A!w$+A!w$/A!w$07!}z/7p!zn$!}z0!}e3D!}e&C!}e&8!w[+=Q2H!$1?$?9!+V_'!+Vb$2C!+Vb/!uq+B!uq+!&7m,!|i$!+^i-!+xr'R!sZ'!sR12S?;!+_2/!+yK/!sW7O3S?<Q2YQ!s_$!ua%S?=!$BR'!z/&!uR2!z/+D!z/~!z/cB!z/2!s6,?:!yu0B!yuXB!yu+B!yu+B!yu/B!yu0>Q>4!yu+>!xx%>A!yu>E!yu&D!yu&?!wI+>Q!ym5D!ym9C!#<9&!yjKC!yj7@O3S?A!ym<!sZ2S?!%BK$?CO3S?D!ys$@!u_+!#9;$ef0O1Q?=Q>TQ!#t]'|!uN$!#tU${!#tU2|!#tU'?9!#tU0?E!#F?&D!sP${!,#`$>;S?F!s7%O2dO3S?GQ?9O3S?HQ47Q1=Q?9!s\$!w?3!,]0%2!,]0$S?I!w?+@f0!w>3F!w>9E!w>S!,]71S?JO2S?KO2S?LO3S?M!wD<!s`4N!wD%OO3!wA$L!wA+i2T1b!~6$Tf1Q2|f0O6!uu5F!uu&E!uu&P!uu+?Q2|!uv3E!uv9D!uv8S?Q!uy>D!z97RO3S?S!us<!sZ2S?T!w-&2YQ?R!|l,3|Q4WQ?OQ4W!uh5H!uh&G!uh&U!uh+A!uh6G!uh9F!#7g'V!uk3W!uk>!-fj1S?X!sZ%YO3Q4n!$$6$YQ!s5$!x3'U1l!x3$Uf0!+h%+?N!se%ZfZ!xC+!zx/!u?,!ya%?Z!y54!vC'W!vC8I!vC&H!vC&[!t&+B!vC6HQ4`!u3$!un;G!un3\O2S?]O2S?^O!+jT8!sZ3!s^%_!u>&^!#3h,!v;-!+l8+!w13O2S?`!vL/!xeF?`O3S?aQ4f!wY%!tu8F!tu7b!x74!,;D%?!,+U$!w53J!w5&I!w5&c!tk+C!tk6I!+nw42H!|]43S?d!wW+f0O2S?e!u;;H!u;7f!u;&e!w214f0Q?\Q7VQ?\!$c?%7]Q!'ul92IO1p+02;p!}u$5!$]y-O2!wT,!yvE!ug3G!ug5!z=,!yv%g!ue%!yK+g!u?+g02e`S?h!#NfFL!wb&!-hc64|f`!{L,!-h$1S?iO2S?j!#Nc+jO!#NcPiO1S?k!#Nf:!+'K$?l!#NiNfCQ?h!uc>!,iK%2!,iK&!w[&DQ!-x3+?m!uw1_!uw,!,hs1S?nO2S?o!uw,o!uw+!/+Z$!#\z+DQ31O2Q34O3S?p!sA37O2Q39O3S?q!sA3!-v~'?r!sA3?O2S?s!vh$n!#RM32Cf!'Ai$?t!vn&!,jXK!z],!|p-!u|,!|[2S?uO2S?v!zK&!|d'vO3S?wQ8!#?y&!~R3?w!#3@&!w2$Q?wQ4|f^Q!st%xO2S?y!vu'xO1S?!$nH$FfC!vx2C!vx/{!sA3!vx,|!sA3!vx,}!sA3!vx$~!vx$uO1S@0!v{5E!v{$@1!v{&L!s5%!v~:S@3O2S@4O2S@5O2f0Q8=Q?yQ@5fN!s1$zQ@4f!&~6$!uX%@3g042dS@6!zm$fCQ3!#AV$f;Q4TO6g02f:S@7!u&+!-zj$30Q2FQ?F!s2%!#DX$@8Q3AeS@9O2S@:!#L_/J!#L_~!#L_aH!#L_1!s6,!#@4'H!#_A6H!#LnWH!#Ln'H!#Ln'!{O$!#Ln&H!#Ln-@;g02fXS@<Q>=Q!vx%=O2O1Q!/&S%!/Aq1!u`+!,B9+!&FS%O2S@>Q32O2O1S@?f?Q@9O1S@@Q4?Q1=Q@?O2S@AO6!z8&@:Q@?O3S@BQ!xk+D!xk'6!xk-6!xk&C!xk%DO2S@E!xk0K!xk~!xkcI!xk2I!xk5I!xk7I!xkXI!xk+I!xk+I!xk/I!xk0FQ!xf&!vs$G!xf-2JQ@>g044>Q48!xt$!xk0PO2Q>8!$uy%!xz&>:O2S@HO2S@IO2Q><!xx%Jf@Q@DO1S@K!xx'JO2S@L!xx,EQ@JO3S@M!xx,!/7@&3;!xx-;!xx&N!xx%OO2S@P!xx0L!xx~!xxcJ!xx2J!xx5J!xx7J!xxXJ!xx+J!xx+J!xx/J!xx-!xu'!vp$Q!xu%]fAQ@OO1S@R!w~&2]O2S@S!w~,P!#9l$@T!w~,F!w~'>!w~->!w~&U!w~%VO2S@W!w~0M!w~~!w~cK!w~2K!w~5K!w~7K!w~XK!w~+K!w~+K!w~/K!w~6!vp$X!}u'!#O91K!#@t1@Y!}O%ZfBQ@VO1S@[!}O'Z!#I`$!xL%WQ@ZO3Q!'zO,fGQ3!sh$\!#@3$@]!#?U/GQ37O2S@^!#@6$@_!sD3!#@6'@`!sA3?O2S@aQ!-$$,2L!u-3bO1S@cO3S@d!#@R2!,$9$@e!#@R%P!#DO4S@fO2S@gO2S@hO!+[%$=Q@!{?%BQ1=f0!uK$!#Y~$g02g\S@!%v_$!#g]$!#;UA!#Z|$@jQ32O2Q33!#^o%1=!tS%Q2HO2S@k!%5l+1!%$j?!%-qE!%56'!'G:$7EQ4MO3O3S@l!%cs&!ta$mO3Q4O!s[37OO3Q@m!&;>'!%$EM2!+1=$i!%$H$1Sf!uu,n!uu%!sB'7SO2!#>Q$3!wL$!%mv+!vX-!vn&O2S@o!#Q+/8Q@\f3O6S@pQ8=Q@_Q@h!w~'J!w~09!w~'S@q!+`K,s!%xc$@r!u+'=!#:|-f0!#:D'!sh,4S@sQ!xf52JQ@jQ@r!sX&Q38Q!x:qDQ1{Q@l!s/&7O!x:&!x7&!tt$!x4-6;!x%c2JQ@nQ2JQ7S!x'&!uO%!%B>$!wx4Q!wa3S@tQ@Ig044[S@u!x=-!%>4]!+H8-!&qD9!+I?D!+g[/0Q1!$vn$!%R{K@v!wF$kQ1GQ7x!%0Y$@HO!%Rh2@wf!+Hy02?O2!#Y%3@^f2O6!zz$`Q@gf1!s1$dQ@f!{,&!#7S'@bO2S@xO1!{=/!#5c-!-6e3S@y!{['!{X&@bQ!{M-f0O1Q!sJ+4!#80&cO2Q@xQ7VQ@b!#[ZDN!uR%@p+02I!#[Z5@af0O6!#73$fAf1g02h9f1Q3JQ3JQ4Tf0O5O2i2V2Hr!tV$V!s+$0S@!'H,%O4i2W3A1!+=;$Wi2X3A1!%@D$Xi2Y3A1!%yY$Yi2Z3A1!w%%Z!%1\+O4i2[3Hms!s?$[!s+:Bi2\4__rc!s4$\!tR$[i2]4Hinv!s4$]!&/Q$n211100001012!s/$0!#vo$Bi2^3Hf!u;%^!sSE_2H!/L+$_!sRC!s+$2!sL'0!sL-123000i2`1e!u-$`i2a4Hsok!s4$ai2b3Hf!%L-$bi2c3Hv!s3%ci2d5Hpin!v3%di2e4Hsc!vt%ei2f3Hs!v$%f!$/#H1o!#\Z$1n!#_?8C!ze+!+tz0O2S@{O2S@!$;`+@!$;`Q@!$;`=1!$-|Tei2g2K!{-%gi2h2R!s2%hi2i2Lt!sM$i!$kN$!,Z4&hO1Q51O2!+FI&!+>V&j!#F8$1k!#F8~!#F8`1i!#F80!s6-!#F8&!s9$4ZO2S@}!#F;-!sQ%!#F;R!s\%P!s0+O!s0'!#F;&1i!#Q5/~O3SA0Q!,O`+!+A_'!+Aq'!+B''qQ4SQ5rQ!,Mv&A1Q62O3SA!s'$3O3SA4O3SA!,>u,j!,LW/!tV$!s0'!,>u+!sB,!,LW0j!,/2>!sH$kO!,/26!sv+!,/2'!s8-!sn'EQ!,Fv,k!'%[$gO!+GsQk!#@&%!+>l'l!zI~!zIcj!zI2j!zI5j!#M[5!sN%!zFTj!zF+j!zF+j!zF/j!zF/A6!&V]$A7!,Fa-!+K\8A6!,FP'!y1$!+K\0jQ@~!,FJ/A0Q5jQA4!zS0!,FJ,i!#<Y&!zS$H!,FJ/!zS1!vd'f!,FJ@!zS9!sv+!,FJ0!zS1mQ!,=$7!z]&]p+01f!,=$R!zb'A7!,=$DA6!,=$>!vy%j!vy1mQA3!vy0!,=$,iO1Q@}fI!&E-&!#5H-!,<eF!u1/!,<eBA6!,<e>!u1%m!u11pQA2!u1/!,<e-!xh$!s0'!+d{+!sB,!,<e0j!,<eC!y+9!sv+!,<e0!y+/!'<IEVQ7W!'<I^!#IGB6!+,F&70Q6e!#IB'SA8!#JL+!%Tw9!,<%]!'dJF!'=+,!,::&!%TmH!s+$!'=-/!s+$!'<~6!+Z1$J!$~7$O2SA9!+bF&f2Q29!s:%:Q1GQ6tf!'=J%8Q1Hf5!+~=%!%UW&1GQ:5!'bG$!,:&=!#LP'!#O]$!s+$!'=c81H!#306O!,t~,k!s?2!,:O'k!#DS-!sS,f2p!#3n&ep+01f!'b}1!#3sN!,:QCA6!,:Q>!}h%p!}h0A1Q62Q!,:L'5!w@$;!'K2&Q1!%XJ&48Q!s=$O2SA!&z@%A!,8w$!#\d%{Q55!xI%!vG-7B!tW&4!sJ<!'%/'!,8DC!,84`!}'1EQ7G!}'-=!{Y+A=!{SO!{827I!y@$f1Q7_O2!z7;!#:+5l!yH+lO1f3!,7U455!#?'$6>!s1%!vJ4!'t8=!,7[1_O3Q!,7AI!+s'17L!,Xc0!%bQv!+52%:Q1{Q2OO2SA>!%b\HMQ1{QA>Q!,7Z&!,7GM!,,`,!,3u$!xoX!+6D&2O2Q!,3V'!|M'!,'',4!+p-6!y96!#FT&!yB6p+01cp+01g!#Wd1!,3-+55O2Q7VQ55!#X^C!sx'^!sx72!'[`%B!}k,iO1QA<O2eQ1HQ6MQ@~Q5o!,'{$@~Q5xO2!#3|4A1!#>f0!,'{0j!,'{=C!,'{37aQ7bQ!,&~;7hQ!,#Y4\!#KMZA7!,#YDA6!,#Y>!#6t${!uv1!,#Y0j!,#Y;E!,#Y27mQ7nQ!+~_9Q7wQ!+vLC\p+01`!+vLX!v4/w!#DlE|!v4B}!v41!+vL5j!+vL=B!+vL37|Q7}Q!+uO;82Q!+rM4]!y1_z!y1Fv!u{B~O4eQ!+rH$A0!+rH4!+pI+!sU$!+q&'A5O3O4SA?eQA?Q!+r>1kQA6!+r>FA1Q!+qb,A@!+qb0kQA6QA@O4SAAeQAAQ!+q]1m!+q]$AB!+q]=m!+q]$AC!+q]$AD!sG6RO2SAE!+q]$AF!sG6\O2SAG!#vd$AH!sG6`O2SAI!+q]$AJ!sG6dO2SAK!+q]$AL!sG6gO2SAM!+q]$AN!sG6lO2SAO!+q]$AP!sG6rO2SAQ!+q]$AR!'2U$ASO2SATO2SAUO2SAVO2SAWO2SAXO2SAY!+q]$UQ8=QADQAYp+01Q!s4$FQAXp+01M!s4$HQAWp+01I!s4$JQA!wf$E!s4$LQAUp+01!we$ANQATf|!s1$PQASfx!s1$RQ4@fw!+q]A!x6$Q!,<j%!+l53AC!sD,!+mw4AE!sD-!+m]3AG!t$-!+m]3AI!sb-!tF5K!sD-!+mM3AM!sD-!+mE3AO!sD-!+m53AQ!sD-!+m$?AZeQAZeQ8aQ5?!x]%8fO3SA[eQA[Q8=Q!+gk$!+gJ$!+fu$!+fY$!+f=$!+ey$!+e\$!+dx$!+d<$!+cn7lO1O2SA\Q!+cn'l!+af&A]O2SA^!s[1J!s[-_Q!+cn'!s[$;O2SA!|'$a!s[06NO2SAbQ1KQ6NQ9!zi$cO2SAd!t&1U!t&-eQ!+cG'!t_,fO2SAg!{S&hO2SAiO2SAjO2SAkO2SA!|E$mO2SAnO2SAoO2SApO2SAqO2SA!|B$s!+cG3!'j^'!'8j+fO!'jB5Q9_Q!+\U1!sN2!+\R'AsQ!+\R0Q9gQ!+Xw2!+R/7Q9jQ!+Uo2g!t48rQArQ!+Uo0Q9lQ!+SA6e!t89pQ!+NyC`p!+DJ;tQAqQ!+Ny'!+M#&Q!+I6F!s|$d!+I69ApQ!+I6'!+Hc&Q9yQ!+FFC_p+01c!+FF9AoQ!+FF9!+F,1!+4Q7Q9|Q!+CD6!+1r78zQAnQ!+CDI!+/u7Q:4Q!+9@C\p!#UA&^!so%!+9@8AmQ!+9@0Q:7Q!+7C7`!tY99Q!+4e7`!uq793QAlQ!+4e0Q:;Q!+2h7_!t>9>Q!+0/7_!t>86QAkQ!+/K$A^QAj!s/$\QA]!st'AQ!++B/!'kj$!++B81!,Pc06!tk5!#`V7g01dD!#RW$g01gZ!-,7%CQ!$2\%Q6]O3!+\x%!#S9'X!#SB,]!#R{'!#R}>!,vI+!#S003!#S0$!,cR,O!+GX`!#Rm%ZO2Q4OQ!-+G'!#a`{72!+-X6!#a<[!wi22BQ1{!%go$QA:Q!,t$&2Q77!w6$!'w2T!#`G8!+vv$At!|6&!z$'!sL5fb!yz-8!{95AaQAi!s/$_QA`!#3D11!+yN/!+//'!zx'!'}q7Q:DQ:Ef0Q9:!sT@!tM&dQAh!s/$bQAc!++B+!-;F$!++B$AuQ1GQ!#=g'!#Vb$SAv!t{5;!,r,$Q;@!+$g9AbeQAuQ!sb+:IQ!+%K,;@!sb@c!+%K%AgQ!&ML$AeQAf!tT3!#VH&n!wr1!s<,p!+s6$!vX5!#k};9~!#kr\!#k:f!,}h,!|<qA9QA:Q79!{}Y!{d&R!{d6!w2'f5!{d>!+#nLQ:!,Es$ZO2SA!'nR%Aw!'yQ96!'|?%Ax!sO&x!sO>]O2SA!'nO%Ay!sO>^O2SAz!sO&z!sO>_O2SA!'nL%A{!sO>`O2SA|!sO&|!sO>aO2SA}!sO&}!sO>bO2SA~!sO&~!'|?96!'|?%B0!sO%B0!'{@96!'|?%B!&F_$QB1!'|?>6!'|?%B2!sT&2!s}>fO2SB3!sO&3!'|?96!'|?%B!+M}$QB4Q!'|?86!'|?%B!'p@%B5!'|?IB6eQB6eQ:_Q6OQ:qO2SB7eQB7Q!'wJ91!++5::N!'w;&B!+1r$QB8!'t70B!,2_$!s{S!'w3,B!'lX%B:!'v60B;!t$X!'w3$B!#p~%B!'l@0SB=!s{X!'w3$B>!s{&>!uz2?!#O2$B!s'$AO2Q!'sh$!s~+!'so<!sI0SBB!t/&B!'sv1B9eQ8=QB;QBAQ!'ur%P!t'B4!sI1SBC!t'&C!'ur1B;!t'%=QB@Q!'vw,!t'B!sI/SBD!t'&D!t'3=!t'%?Q!'vw+N!v-=!sB%SBE!su&E!v#3?!'vw=Q;8Q:O!'sH&BF!sj&F!'sHB:O!'sH/B!+E@$QBG!'rlB:O!'sH&BH!sZ&H!sZG!'sH$BI!sZ&I!'sH;BJeQBJeQ;?Q8VQ;CO2SBKeQBKQ8=!'jw'1oQ:OQ;JO4SBLQ!'k8,!s?&NO4SBM!s?6QO4SBN!s?6UO4SBO!{;&PO2SB!,;6%;]Q!'k#&Q;_Q;`Q!,7y6Q;dQ;fQ!,4#3!u}+!$9a$:!-Uf%BR!'eb0BR!'eb+O2eQ;j!tc$!'eZ+Q;l!&TN'!u$&!'e/%!s1%!&T@3BL!zC%MQBQ!u=$pQ!'B961o!'dS0BS!&hJ';yQ!'`C-hO2SBT!up0!'`C$BSQ<0!&dM'1o!'^r-Q<2Q<3!vP9<6Q<7!vP2Q!'Wm$<CfSf1Q<SQ<H!&]J<!'Nb&!%vT&SB!'md&!s>+O2Q!'NW4!'O:'BVO!#v_/SBWQ<m!tX$!&ZbeBR!'Fj$BX!xU0!'FjA1oQ2HQBXO1Q!'FU9!xm&!'FU,!'FG,!sC%!'F9&!s1%!y25M!y2%NQBPQ8=Q!'Ev$!'-V31o!'Ek0BY!y2+<{Q=0Q!x}5<tQBYQ!'@[,1o!'@[-Q=2Q=!x}:=7Q=8!x}3!&f\$==!x}$!'5h@BUQBWQ!'2,lBR!'2,$BZ!x,/3eO2SB[!x0-!vU72HQBZO1Q!'1u9!x0&!'1u,!'1g,!sC%!'1Y&!s1%!x05N!x0%O!#MU%!'15$!&v&31o!'1&0B\!x0+=QQ=S!x06=MQB\Q!'+C,1o!'+C-Q=UQ=V!x0:XQ=Y!x0:[!x0%!&}-?!x0&!&yKhB[!}+0!&yKA!wz&[O1Q!&y;9!wz&!&y;,!&y,,!wz&e!wz,!&xw5BO!#=^/!&dK&!sb%!&ct%!&d@?!&d/+SB]O4SB^eQB^Q!&d$+Q!&c{-4SQ!&c{+B_Q!&b-'B]p!&ei$AQ5<Q;B!&^w/0Q2zQ>3Q>4Q>=Q>@Q>BQ!&KSJ!&KJ-SB`O3Q>EQB`Q>IO9SBaQA@Q4?Q!&F?3!s@$O4SBb!&F?&Q!&F:1!u4%!&F5,Q!&F0$;AO2QB]!&F0/Bb!&F0$Q!&BF<Q>XQ;9Q>ZQBaO1SBc!&>^7Q>\Q>]QBc!yK$3KO3SBd!#rp%!&85'4!%lzA1Q;9QBa!%dl62!w8&1!%990!&/|&;9Q>a!to&!$Mm$>cQ;9!sX%>d!s@&fO!%w3-!{{&2!&>,:3!$RA%>1!$OX$>2!$O%$BgQ!u{0!u^55!u^B2QBg!u^:3!u^&2!u^9BgQ!uV,Bg!ss&!uN9!$_W>>i!$_@/fI!~H%1EfIO!$^sO!$g['3O!%Cs2!$_13>gO!%f~R!wY+>f!w;4!&>hB!w#-!&>N8!vh,!&>N&!vh4!y#06!$~w~!$~wa4O!$XB/!s6-!#CO'4O!$~w5!sN$!$~wS4!#Rh&!s0%O!s0'!$~w'4!$XB-BhQBc!&6F,!|?+!$e5'8!|?B5QBh!|?:6!|?&5!|?1!&6F&Bh!|?/h!ss&!xU1!%piI9!t8&8!%F0$B!|Q2M!|Q+M!|QZ7!|QE!vM%;f1O2SBj!|]T>XQ>oQBc!&2Y,!#4l+uQ!sx3!wJ0!+K4&9!{l~!{lc7!{l2!s6,BV!{]07!{]X7!{]+7!{]+7!{]/7!{]0k!zq/B!#41+!&2P&Bk!zZ/k!w'%!zZ3!wl3!&2G&<!|AB9Q>t!|A::!{/&9!|A1!&-f't!#5p-t!sP%!te0!|?J=!t6&<!|?&l!|?1Q!|?+Q!|?Z;!|?K?!%ysW!w>0}Q!&6S?<!|+&=!|+~!|+c;!|+2!s6,!#8r';!#8r6;!|;X;!|;+;!|;+;!|;/;!|;0m!|;0l!zT+!&-E&Bm!|;/m!w:%!zT1!wV/=!wV&>!wV~!wVc<!wV2<!wV5<!wV7<!wVX<!wV+<!wV+<!wV/<!wV0n!#3C9>!~3&=!#3C0!&-E&Bn!wm/n!sP%!wm-!#3AIA!t4&@!#3A%o!#3A0U!#3A'U!#3AY?!#3AJC!&-6`?Q?0!{@0o!vQ+!&&U0A!zg~!zgc?!zg2?!zg5?!zg7?!zgX?!zg+?!zg+?!zg/?!zg0p!z//p!yK%!z/0!yr3B!yr&A!yr&q!wX+=!%{[-!sI%!%gI-?4!yI0!%w1>@!yu2!sT&!%t09!sT9!u6%SBr!&&#1!u#0!yY%?5!%~X-5!u1%>@!u{3!&1j,>!ua3B!ua16!uaC?!uKCA!uK>!|\%!%}W$BrQ?EQ!%|?7!&$>,@f0Q?D!se+!%yv6!&,7,?Q2|Q?<!ut'!%tC%C!%tC+!%z0,!%q_&?S!%v''!t3,!%uv0BO1O2SBsfX!tC,!tq-!so'AQ4nQBsO3!tN2Q!tN-!%vU+!%nY/p!%~M%!%uN&?L!%f_%Z!tf9!%ny,!%{A3SBt!tw/!uh5!t@+EQ4`QBt!tA&RO!%r-0?T!sv$!uD/1{Q?KQ1!%sz&!%uM,!%s`,!%u:%!%r}%!%tl$!u8,4f0Q?JQ7VQ?J!#d@%!%=s=GO1p+02!&=Y$!%rO<!vtB!vQ3!0_x2!%rL0J!{E'!wC-Q!%r<=?c!#:C0!'\z&E!1>u$!#:CI!%il33MQ@!#9wO!%qD7?[Q!%pq-f]!tk+]O!%pL1!%p7$!%oz$!%oe-!%o[%\!#;r3!%oR'K!%oRQ!y8%!w5&X!w5+bO3SBuQ!%o'+!yu2Bu!wT'!uD$QBuf\O2SB!+}L$Ef\!uH+!%nt%!%n_$!%nJ$!%n5-!%n'%X!uH4!%mw'J!uH=SBwO2SBxO2SBy!%mt&BvQByfRQ8=!tW'BxfQQ!%mx+BwQ!%ms$H!%ms'C!%ms%!%]/%!%mC1H!#>V~!#>VaF!#>V1!s6,?!#Su0F!#>GWF!#>G'F!#>G'F!#>G-F!%\M/!%ly$@?Q@@Q@AO6Q!%kt'!%kI1I!vq~!vqcG!vq2!s6,!#BI'G!#BI6G!w$XG!w$+G!w$+G!w$/G!w$0!%k;$@JQ@KQ@LO6Q!%i|'!%iQ'@;Q!%ek'Q@RQ@SO6Q!%eK'!%dx'@FQ!%a:2?!1{;$BzQ!%`r'Bz!%`r0Bz!%`r$!%`Z$!%`B$!%`,-@aQ?kO3SB{!~+1eQ!&$^2SB|O2SB}O2SB~O2Q!%ZT'B~!%ZT+!%Z>'@rQ@sQ@tQ@IQ!%V?5@vQ!%Sj4=O!%SjAB}!%Sj$B{QB|!%Sj2?iO2SC0O!%Sj2@YO1SC1O!%ST0?iQ1!%ST1!sJ+!%ST&?kO2QC0Q7VQ?i!#<_DL!u<%>!xs%!%ST;!%Rz+!sB$W!s+$X!s+$!#{:$!%R^/!s8$!%RW;!s+$!%RO%!s+$]!%QFG^!sLH!%R:c!tl$`!s+$!'lh$!%Qw%!s+$!#}[$!%RY$!%Q_9!0$}+fA!#<j'AO1Q!0#-:ei2j2Ge!s5$jf0O1n200212T!tg%2!tp$!s'$i2k2b!to%!%Sv$Ti2l2K!w5%li2m2R!s2%mi2n2E!s2%n!sD%!s>'o3Kb!%T2$oi2p3R!s3&pi2q2K!ua%qi2r2R!s2%ri2s2E!{H%si2t2E!%=I$ti2u2s!t0%ui2v2s!$P=$vi2w2s!sV%w!#UZH1[!%Tx%ZQ2!0m29Y!$QV$G!0m2+YO1O!#UgW!0MS3!#Ug:1]!%TyWx3C8!wi%xi2y4C13!v'%y!s:'z4C12!sH%z!s@%i2{5C59!sO&{i2|4C17!s4%|i2}4C15!s4%}i2~4C17!$R%$~i303_H1pB0130i312MS!s2$1!{D7!{j/i323_H!s3$32!sSE32_H!sR$3!sRE42Hz!sR$4!}??2!sR$53Khs!sS$5i363Kw!s3%6!t4+0!t4;73Kwr!sS$7!sSE83Kin!sS$8!sSE93Khl!sS$9!sSE:3Kp!sS%:!sSE;3Kw!sS%;!ve?!v9%<3P26!sS$<i3=3P25!s3$=!vs+!t5<>3P24!sS$>!#5aBi3?3P23!sS$?!xIE@3P2!{Q$3@!sSEA3P2!zX%A!sSEB3P2!zL%B!u&EC2P!tT%C!t#ED2P8!sR$D!sR=i3E3HL'pB213E!#4aE!&#5%<Q2xQ!&#5%<Q2xO2dO3Q1=ef!&R'$!sU+1Q?G!s>$0!#L</f0Q2~fD!#50/!s5$!#5,1!#>+%Cf1Q@8O!&<8$!s>3CO!&<5$!s>3NO!1w351Q@UO2!#5j'fD!#5g8!$1i,!26M$@N!s/'U!s/'8!s/'CQ!26q-3EQ!&&F+E!v7%!sF0F!sF-F!sF6G!sF-G!sF&!27P1!$3C%!#7[-fH!#7XV3F4Lil!}/$3Fi3G4Lai!s4%Gi3H4Ln!s4&Hi3I3Lhs!s3$Ii3J3Lw!s3%Ji3K3LIN!s3$Ki3L5Lstrm!s5$Li3M3LHD!s3$Mi3N3LPV!s3$Ni3O2LW!s2$Oi3P2LS!s2$Pi3Q3Lsp!s3$Qi3R4Hin!#5o$Ri3S4Hst!#5P$Si3T4Hms!s4%Ti3U2HL!s2$Ui3V2HK!s2$Vi3W3HRI!s3$Wi3X2s!}M%X!uy$Fi3Y4reg!t/%Yo").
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
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc4). intros i Hi. cbn beta. subst h'.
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
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc6). intros i Hi. cbn beta. subst pv'.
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
