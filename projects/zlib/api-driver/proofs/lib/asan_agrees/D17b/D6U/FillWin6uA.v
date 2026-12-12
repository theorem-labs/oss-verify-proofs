                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWin6uA () := KReplay.lz_vm "#%H%I47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!sr+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!ur<6option!sH/!uH4Z00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E16MemRel5cellsC:!siT4D17b3D6U6Segs6u8s6u_segs!wE>Z!vS/!uc23nat!sEC1!vI25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!ta@1!s`>t!sB<3pow!w?`6mapped!t/=mul!ue82eq00C8!tIT8PropExec4getrC<!x`]:FillWin6uA3FXG4Walk4hlRP!v/Y:SymEx2Expr2zw!v/=add!u+wNK!}YD1K!wO74True01C!se@4BvWf!|mV8ZlibSpec6zmodel<DeflateState9ds_w_size!w8Z!v%&Mem5fp_sp!smd4fp_S!slY8DSLayout8dsl_SIZE!t\hW!t\cp_wind!~D[!w%2PV!t]b6p_prev!t[hHD!t[ehead!{=s<ds_hash!{@i7fp_strm!ube!sl^Z!yd'z!{Bk5fp_IN!t]b5zp_in!x-f6ZIface7arr_len!y$s8cs_input!t#s7ds!xE%!s~f!wb'!v-$wf_wsr!xThwf!tlwhsr!s}s5wf_ni!wis:cs_next!zgi!u#4a!u#t;cs_avail!u$v8wf_inlen!#AU<sub!sC<>pow_pos_nonnegI!#@]<!#Gn<:pow!sf&!#Ht;4list01I4!sj&9micromega:ZM!s1';!t#%!v4$!#Ll=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#O~<!v>%1K!#SJB2!t3E4!t}I5!x9<8B!v;&!sH6!{f-CZ!sT$Checker_soundK!#OP:!uP=!#Xh$1!t:A=!t:0C!{X<4findC!tS78eq_ind_r!~w<6modulo!sF<9mod_small!#?Wqget!sxm8arr_ini!syn<!ts&!s}k;LmatchModel2pb!#?KX!#V}%<cell_read_at!|&E!}ZF5!|MI!#3>E7!zG86!zG%!ul`4cell!{/=of_nat!#Yl9x!#Yl`3rdn!#4TC1!#cn:?!s<26BvBase=bytes_le_to_Z!vU,7Classes9MorphismsFtrans_co_impl_m!s>&!sY5?Relation!s6&=eq_Tran!#cW$!t1?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sUM8symmetry!t$IS!sT%ic!#br?3I!z$U6CatSim6msteps!#aYamkst!#_SuPC!#5]U!#h827s6u_rom!#G1<eqb!u3s5hlPCX!vrV7CatExec6w!}b$!~?SZ_to_le_!sc%!uKr3sh!#\@Y9!#f2$Tac6reg_in!#J1A2!#@UA2!x;<4lan!#jD=lt!#;NY!#hD,6szwrap!t3<8eqb_spec!#Ht;7reflect00!u^,5Lists7ListDef6Forall02I!#:^X!t|%8sidecond!#rT[!sn'c_denot!xlc3mkEC!v4;3app!yudNoVals!#YGc3fam!#UGr9ds!#gJ_!ve-F0'K!y/i1K!#{q?5Instr;branch_!sX$5K!|Oc4e!#DR$!sni2!snj9!snj1!w`j!w-k>!xPT!#R[6!#Z/:2!#I=C5Psatz06!sOK4!#Ih=3Pol!#U~E!sp&!u>O!#XaF3!#91c2!#}X=7add_0_r!#8aB1!#7q_9scs!#7rh=!t^%_of_rev!#W873and!t~[!t7,7pins_ok!#^3<prod00I!|>i0K!t6A1!xtev!#A}c8vb_goals!v3<3nat00!#VEq8wb_range!#WErwb!txsp!tx'!wtc3vf!{%d8f!wu&!{rdrg!so$!#DE_6region00K!slg!#75K5!sOK7!#58_7flat_ok!#E><s!#[][!up&sok!t/@fst!#NwJ>Riscv!sE+8store_ok!#\d<to_na!#7dc>symex_!t=+!wa5;Zify!#W1%;rew_iff_rev!#^-2Peano2le!#ns7!sk/5mkre!#_534Znat5Nat2Z6inj_le!$58@;bv_unsigned!t?B7!u+&!sMB9and!#]x$!sOB6eq!su%!#;158!v<%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!w8E!#Mje8!#3z%!#4kc;!z2&oun!$<Is3fwC!tnc4RVal!#5j_9sym_state!#I}Z!#?u36!snj=!snj;!snj<!snj4!#;Q`sentry!#;Qb!sl&1I!ySj!#ZM`3run!}bd!uH$!t]%!#;/;6length!$P>=N00!#7u@5bv_eq!#>/`regs_ok!#=ja_reg!#B~dchanged!sndsr_pins!uJ`5sr_i!#@yainv!vyc4s_pc!sh`9mem!#Qk^!v-+_log!$%r9x01!$$_;tra!wQb6s!$#f$3!{r%7tactics<f_equal_hel!#=>c:!#jy$_sub!u@83not!#X4E7!#zo75False00!#=Nr<slide_val_eqI!#eHq=d!s3%!#6T'!u3r2RI!#uLsCSTL!#t<sLREGS!#vJ^!s|/BSI!#j9r>ds_match_star!$HMs;!$HM$!t&x9ds_insert!|%zfields!x'j5ub_S8!sso1!ssj8ub_strm!svs!uck6ub_hd2!stnpv!stoinp!{As7ds!$[L$!s~v!$Zoi!$;A%3arr!ttwwra!$c3d3z!$/Ct3FRM!#?wY!$:9$9!s7$_ou!tit2LF!thY!$^B'?dsl!#8]/!#?w7proj1!t8b;dsl_scalars!sqg!#}u$A!sqb9dsl!}/$!sohhead!so[!$`O&;z!vFd!sq'9zsl!$_K%!y<fblock!#>sx>ds!t,0!t|a<!z$$!#?j&!sra:d!va$se!spd=!y7$!$iz`!$p_0head!uUg!$sv%!#;fh;bs_check_ok!$J-D6!$8M<op!$7]<=mod_pos_boun!$nks?set!#GIq!#<&%6wrap32!u#s<set!#HC{!v+$!}Sd!#=:,A!$A//_eq!$Cu<7mod_mo!{LZ!#cF,:!$>F$!t;$!x<l:!x<%!to$4!#px2divBZminus_mod_idemp_l!#>?r;RI!xg,!t&r=CSTL!t+|>RI!|r0!t,r@!u3$!t/~>RI!{|0!u6x!t//!$FA;lt!$FAA8BoolSpec!$,zg!$r$0set!#TAy9RI!t$z;!vz$!t&%!$<_S6!sXT!#tLj8!#Hj<!$Mz<6ltb_l!#fJ]Aux>!#6;$32!$fi$!$=@M3!$Ob=xor!u+Ag!$ZAE;!$[D&it!$ZDEBPreOrder!$[L,!tQ;;le_preorder!|h<:comparison!$:&=!sL/!$#t69SatDivModCZ_mod!$w1%!s,&!|ftLREGS_via".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Notation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Definition FR : Z := 272.
(* 1.4 UBSan: fill_window 96 + read_buf 48 + adler32_z 128 = 272 bytes of stack (1.3.1: 80 + 48 + 128 = 256) *)

(* [comment removed for export] *)
Lemma bs_check_ok : forall bs ws, - 2 ^ 62 <= bs < 2 ^ 62 -> 0 < ws < 2 ^ 16 ->
  szwrap 64 (bs mod 2 ^ 64 - ws) = bs - ws /\ szwrap 64 (bs mod 2 ^ 64) = bs.
Proof using .
  intros bs ws Hbs Hws. split.
  - rewrite <- (szwrap_mod 64 (bs mod 2 ^ 64 - ws)) by lia.
    rewrite Zminus_mod_idemp_l. rewrite szwrap_mod by lia. apply szwrap_small; lia.
  - rewrite szwrap_mod by lia. apply szwrap_small; lia.
Qed.

(* [comment removed for export] *)
Lemma even_plus_shl1 : forall p i, p mod 2 = 0 -> 0 <= p -> 0 <= i -> (p + i * 2 ^ 1) mod 2 ^ 1 = 0.
Proof using .
  intros p i Hp H0 Hi. change (2 ^ 1) with 2.
  rewrite Z.add_mod, Hp, Z.mod_mul by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Definition BSI (s : deflate_state) : Prop := ds_strstart s - 2 ^ 62 <= ds_block_start s < 2 ^ 62.

(* [comment removed for export] *)
Record ub_pre (S : Z) (p : ds_ptrs) (zp : zs_ptrs) : Prop := UBPRE {
  ub_S8 : S mod 8 = 0;
  ub_S1 : 0 < S;
  ub_strm1 : 0 < p_strm p;
  ub_strm8 : p_strm p mod 8 = 0;
  ub_hd2 : p_head p mod 2 = 0;
  ub_pv2 : p_prev p mod 2 = 0;
  ub_inp : 0 <= zp_in zp }.

End FXG.
Ltac open_ub HUB :=
  pose proof (ub_S8 _ _ _ HUB) as US8; pose proof (ub_S1 _ _ _ HUB) as US1;
  pose proof (ub_strm1 _ _ _ HUB) as UST1; pose proof (ub_strm8 _ _ _ HUB) as UST8;
  pose proof (ub_hd2 _ _ _ HUB) as UHD2; pose proof (ub_pv2 _ _ _ HUB) as UPV2;
  pose proof (ub_inp _ _ _ HUB) as UINP.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.   (* [comment removed for export] *)
Variable ROM : (word -> option byte) -> Prop.   (* [comment removed for export] *)
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap1 : ds_wrap ds = 1.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
(* [comment removed for export] *)
Hypothesis HUB : ub_pre S p zp.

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
  [(sp - 272, 272); (S + 128, 4); (S + 152, 8); (S + 172, 12); (S + 5932, 4); (S + 5952, 12);
   (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, 24); (strm + 96, 8)].
(* 1.4 (      , as unit-d's plain port): (S + 5952, 12) = high_water (8 bytes at 5952) and slid (4 bytes at 5960,
   set to 1 by `sw s9,28(s2)` at        ); 1.3.1 had high_water at (S + 5944, 8) *)

(* [comment removed for export] *)
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6U_LO <= x < IMG6U_HI -> False.

(* [comment removed for export] *)
Definition fr_layout : list (Z * nat) :=
  [(8, 8%nat); (16, 8%nat); (24, 8%nat); (32, 8%nat); (40, 8%nat); (48, 8%nat);
   (56, 8%nat); (64, 8%nat); (72, 8%nat); (80, 8%nat); (88, 8%nat)].
Definition fr_vals : list Z :=
  [bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 22);
   bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 19);
   bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 8); bv_unsigned ra].
(* 1.4 UBSan: a 96-byte frame, s9 saved at 8(sp), word 0 unused (1.3.1: 80 bytes, s8 at 0(sp)) *)
Definition FRM (m : word -> option byte) : Prop := fields s6u_segs m (sp - 96) fr_layout fr_vals.

(* [comment removed for export] *)
Definition CSTL (s : deflate_state) : Prop :=
  arr_len (ds_window s) = 2 * ws /\ arr_len (ds_prev s) = ws /\ arr_len (ds_head s) = hs
  /\ cs_input (ds_strm s) = cs_input (ds_strm ds) /\ ds_wrap s = ds_wrap ds
  /\ ds_w_size s = ws /\ ds_hash_size s = hs.

(* [comment removed for export] *)
Definition RI (m : word -> option byte) (s : deflate_state) : Prop :=
  zstR m S p zp s /\ FRM m
  /\ mapped m (sp - 272) 272 /\ mapped m S dsl_SIZE /\ mapped m W (2 * ws)
  /\ mapped m PV (2 * ws) /\ mapped m HD (2 * hs) /\ mapped m strm zsl_SIZE
  /\ agree_out LF mem m /\ (forall x, mem x <> None -> m x <> None) /\ ROM m.

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fr_layout_within : layout_within fr_layout 96 = true.
Proof using . vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Lemma RI_transport : forall m m' s s' (G : franges),
  RI m s -> CSTL s ->
  agree_out G m m' -> (forall x, in_franges G x -> in_franges LF x) ->
  (forall x, m x <> None -> m' x <> None) ->
  (disj_franges G S dsl_SIZE -> ds_window s' = ds_window s /\ ds_prev s' = ds_prev s /\ ds_head s' = ds_head s ->
     dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m S p s' -> True) ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p s' ->
  dsl_windowA s6u_segs m' p s' -> dsl_prevA s6u_segs m' p s' -> dsl_headA s6u_segs m' p s' ->
  zsl_scalars s6u_segs m' strm zp S (ds_strm s') -> zsl_input s6u_segs m' zp (ds_strm s') ->
  disj_franges G (sp - 96) 96 ->
  RI m' s'.
Proof using HFW HLFimg ROM_local.
  intros m m' s s' G (Hz & Hfr & M1 & M2 & M3 & M4 & M5 & M6 & Hag & Hgr & Hrom) HC HagG HGLF Hgr' _
         Hsc' Hw' Hp' Hh' Hzs' Hin' HdF. open_fw.
  unfold RI. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
  - unfold zst. split; [exact Hsc'|]. split; [exact Hw'|]. split; [exact Hp'|]. split; [exact Hh'|]. split; [exact Hzs'|exact Hin'].
  - unfold FRM in *. eapply (fields_agree_out s6u_segs G); [exact Hfr | exact fr_layout_within | exact HagG | exact HdF | lia | lia].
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
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p s.
Proof using HFW.
  intros m m' s G (Hz & _) Hag Hd. open_fw.
  eapply (dsl_scalars_agree s6u_segs _ _ _ G); [exact (proj1 Hz) | exact Hag | exact Hd | lia | unfold dsl_SIZE; lia].
Qed.

Lemma zst_keep_W : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G W (2 * ws) ->
  dsl_windowA s6u_segs m' p s.
Proof using HFW.
  intros m m' s G (Hz & _) (Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & Hw & _). unfold dsl_windowA in *. rewrite Hl in Hw |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hw].
  replace (1 * (2 * ws)) with (2 * ws) by lia. exact Hd.
Qed.

Lemma zst_keep_PV : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G PV (2 * ws) ->
  dsl_prevA s6u_segs m' p s.
Proof using HFW PV2.
  intros m m' s G (Hz & _) (_ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & Hpv & _). unfold dsl_prevA in *. rewrite Hl in Hpv |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hpv].
Qed.

Lemma zst_keep_HD : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G HD (2 * hs) ->
  dsl_headA s6u_segs m' p s.
Proof using HD2 HFW.
  intros m m' s G (Hz & _) (_ & _ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & _ & Hh & _). unfold dsl_headA in *. rewrite Hl in Hh |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hh].
Qed.

Lemma zst_keep_Z : forall m m' s G, RI m s -> agree_out G m m' -> disj_franges G strm zsl_SIZE ->
  zsl_scalars s6u_segs m' strm zp S (ds_strm s).
Proof using HFW.
  intros m m' s G (Hz & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & Hzs & _).
  eapply (zsl_scalars_agree s6u_segs G); [exact Hzs | exact Hag | exact Hd | lia | unfold zsl_SIZE; lia].
Qed.

Lemma zst_keep_IN : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G INP ILEN ->
  zsl_input s6u_segs m' zp (ds_strm s).
Proof using HFW.
  intros m m' s G (Hz & _) (_ & _ & _ & Hinp & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & _ & Hin).
  unfold zsl_input in *. rewrite Hinp in Hin |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hin].
  replace (1 * ILEN) with ILEN by lia. exact Hd.
Qed.

(* [comment removed for export] *)
Lemma RI_updS : forall m s (off : Z) (w : nat) v s',
  RI m s -> CSTL s ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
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
  zsl_scalars s6u_segs (wbytes m (zw (strm + off)) (Z_to_le_bytes w v)) strm zp S st' ->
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
  arr_len w' = 2 * ws -> cells s6u_segs m' W 1 1 (2 * ws) (arr_get w') ->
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
  arr_len h' = hs -> cells s6u_segs m' HD 2 2 hs (arr_get h') ->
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
  arr_len pv' = ws -> cells s6u_segs m' PV 2 2 ws (arr_get pv') ->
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
      [(addr! (AddrU.f_fill_window + 0x68)); (addr! (AddrU.f_fill_window + 0xb8)); (addr! (AddrU.f_fill_window + 0x124)); (addr! (AddrU.f_fill_window + 0x150)); (addr! (AddrU.f_fill_window + 0x17c)); (addr! (AddrU.f_fill_window + 0x1a8)); (addr! (AddrU.f_fill_window + 0x1b0)); (addr! (AddrU.f_fill_window + 0x1c8)); AddrU.f_read_buf; (addr! (AddrU.f_read_buf + 0x60)); (addr! (AddrU.f_read_buf + 0x94));
       (addr! (AddrU.f_fill_window + 0x20c)); (addr! (AddrU.f_fill_window + 0x294)); (addr! (AddrU.f_fill_window + 0x348)); (addr! (AddrU.f_fill_window + 0x364)); (addr! (AddrU.f_fill_window + 0x408)); AddrU.f_memcpy; AddrU.f_adler32; AddrU.f_crc32; AddrU.f_memset;
       (addr! (AddrU.f_fill_window + 0x440)); (addr! (AddrU.f_fill_window + 0x43c)); (addr! (AddrU.f_read_buf + 0xf0))] [].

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
(* [comment removed for export] *)

Definition hlPC (hd : bool) : word := if hd then ((waddr! (AddrU.f_fill_window + 0x124)) : word) else ((waddr! (AddrU.f_fill_window + 0x17c)) : word).
Definition hlPCX (hd : bool) : word := if hd then ((waddr! (AddrU.f_fill_window + 0x150)) : word) else ((waddr! (AddrU.f_fill_window + 0x1a8)) : word).
(* 1.4: the prev loop exits at the slid store `sw s9,28(s2)` (       ), walked by hx *)
Definition hlRP (hd : bool) : reg := if hd then (13%bv : reg) else (12%bv : reg).
Definition hlRN (hd : bool) : reg := if hd then (12%bv : reg) else (13%bv : reg).

Section SlideLoop.
Variable B : Z.
Hypothesis HB : 2 <= B /\ B < 2 ^ 63.

Local Ltac hl_run pc dirs k a F pins :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs fwC 14%nat dirs [RVal (EApp1 F (EVar 33))]
    pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 16)] NoRegions
    [B; k - 1; ws] NoVals (fam (ds_window ds) a a (cs_input (ds_strm ds))) F0'
    (mkst regs pc m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split;
      [ exact Hms
      | split; [ symex_reg HR (13%bv : reg) as A; rewrite A; change (2 ^ 1) with 2; rewrite ?szwrap32_small by lia; f_equal; lia
      | split; [ symex_reg HR (12%bv : reg) as A; rewrite A; change (2 ^ 1) with 2; rewrite ?szwrap32_small by lia; f_equal; lia
      | fr_weak Hfr ] ] ] ]
  end.

Lemma hl_step : forall (hd : bool) regs m (g : Z -> Z) k n,
  cells s6u_segs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) -> n < 2 ^ 31 ->
  mapped m B (2 * n) ->
  getr regs (hlRP hd) = zw (B + 2 * k) -> getr regs (hlRN hd) = zw k -> getr regs 10 = zw ws -> getr regs 20 = zw 3 ->
  1 <= k <= n ->
  exists R, msteps s6u_segs (mkst regs (hlPC hd) m s6u_rom)
              (mkst R (if k - 1 =? 0 then hlPCX hd else hlPC hd)
                    (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1))))) s6u_rom)
    /\ getr R 13 = zw (if hd then B + 2 * (k - 1) else k - 1)
    /\ getr R 12 = zw (if hd then k - 1 else B + 2 * (k - 1))
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HB HFW.
  ltac2:(KReplay.run1z (kr_t_FillWin6uA ()) [] "#+Z\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000Pg001<S11g001ZS12g002?S13g002dS14O1O1S15O1S16g003IS17Q11Q13!s%4!sR$O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003lS1?Q!ss&8!s_%@O1pB1000g004NS1AQ1A!s7%Q!s2$g004lg005oS1Bf3p,1Bg007;S1C!tP,S1Dg007YS1EQ1Eg0088S1F!s@%Gf0f2O7!sq%8WS1Hg0092S1Ig009NS1Jf0O2S1Kg009lS1L!sV$2O2Q1HQ1IQ1Jf5f1O1O2Q1L!s1%Q!tJ&!s%>;!tK%MO1S1N!vC%!vI'OO1S1PO1S1QO2O2!uc%i201ipB1120Q1Lf2g00:HS1RQ1D!t<$2!s%-!ui&SO1S1TO1S1UO1S1VO2S1WO!s`$ef6!vG&;iS1XQ1Df3O2O3g00<FS1Y!wU%<`S1Zf8g00=aS1[f9O1!se$?6S1\g00@:S1]p,1BQ!si%5O2S1^O2O1O3Q!sk$Q1Zf9g00@WS1_f:!vC%\f6!sH1:g00AlS1`Q16!vY'!yt$aO1S1bg00BOS1cg00BkS1d!sL$bO2dO3!su$g00CNS1ep,2ds!uq%f!t,/;Q!t$0a!sI%gQ1cQ!ss&g!ss,!vk'!vb&hO1S1iO3!xZ'C!s@$f9O2Q1If9f8O2!v1$DhQ1B!xe42!xh72!s/1!t:,jO1S1k!xz/O1S1lO1S1m!s<3n!t:72Q!sO5o!tc:2Q1l!sR1O1S1p!sT78!sJ1qp,3memp,1Sp,2spp,1pp,2zp!wF$p,3HFWO<!vO'q!sJ$!vM$!s0$Q!zq0!zW$rO1S1sO2S1t!vl&Eo!vl$nQ1oQ1pQ!tARJp,1S!t@$Q!z]$Sg00G5O2Q!t-+H=!t-\LQ1Jg00ICS1up,1p!{9%IQ1]Q!s7'!{t%Q!zO,2S1v!tM/JK!uU`g00KRS1w!tM3!s7&Q!t;1LX!t;cM_S1x!t;3x!ub/g00NeS1y!ug+!tO/PB!tOcQKS1z!tO3!s7&g00RQ!t=/SY!t=cT`S1{!sI$!#7{%!t>$!s8'g00Ue!#8{$W7g00XPS1|!#4%,}O2S1~!t`/Yh!xz,Q!vC+!s,$g00[?!t~WS20O4!#4C,NO1S21!z202!vI%!tH,CQ1OO1S23O2S24!ti$\F!ti<Q!t024!sH/!wM&!s5'Q!#:H$g00]]!swC!w'&_3Q!vU/25!se$`N!t^IJg00ad!sh16!wr%26!#3i,:O1S27O2S2!#7O&c@!toF]Q25Q!sw%~O2fCg00dYS29fF!v%'O2S2:g00e6S2;!t<$sO2S2<!#3#$Q1DO2S2=!tz%!sB$!s?'t!#=g&!s+%S2>!sK'!sY$?g00e^S2@g00f:S2A!t&%f1O3pB0000i212HapB0121S2BQ2?Q2@!si'!t'/!sF$CQ1ci226__sat3pB2122i23!s6%4!s6$3S2D!si$!#B'%f^S2Eg00g>S2F!{U$gjS2GQ!s3&hJS2H!sP%hhS2IQ1Af2O2S2Jf1g00iFS2KQ1AO1O4S2Lg00idS2M!s8$g00jBS2Ng00jfS2O!s;'kQS2Pg00l0S2QQ2Qg00lPS2Rg00m0S2SQ!sQ&Q2PQ!sG$Q!sB%TS2T!sB:n8S2U!tt%ncS2V!uT$!x$,Wg00oFS2Xg00omS2Y!sF$4O2S2ZO4g010PS2[O7S2\Q!t29Q!t,$Q2ZQ2XQ!sf&3!t-+]O4Q!sf%^O7g0110S2_Q2QO1Q!uE9!t4B!u6%JO2S2`Q2Xg011RS2a!tP'WO3S2b!tB+c!stBbg0125S2dQ!tw+O7O8g012\!s^,RO2S2eg013>f0f2g0140S2fQ10g014JS2gO2S2hQ1Y!s9&j!#G>$Q2gO3dg015!u+&f1O3O4S2ii244__ff!z5$4i258__varmap!s8$5i265__wit!s5$6i274__x1!{R$7i284__x2!s4$8S2j!zo%!#Bv10O2S2kQ1If0f1!#Hr/Q29f1!xr/lO2S2mQ1LQ2l!#IF$!|I-7!s+$8S2nf0fGfHf>O3i297__arith!to$9i2:;liafast_de!u;%:!tA-fGQ2:O1S2o!#4H%o!#5~'165S2pQ1AfHQ29fG!tg/qO1S2r!uR$Y!{%$16SS2sf0!sd$fIQ29fH!sW/tO1S2uO3i2;1z!v>$;g0173S2vQ2rQ1QQ!~@+2E!}~$Q!~-&Q!}v%!sl$wQ!}]&Q2N!yT9!zxW`!|-$Z!zZ+x!|^Ed!{V'QO2!z]+S2yQ!|Q+yO8Q2eQ2i!y`%!yT%!yK%!yC%S2z!y2'KQ1L!vY&O2S2{!wd,!ul$|Q1Lf!#:^&!xo/S2}f0f!yM$I!w3/~O1S3!{O$!xs%!xd&3g017V!wu%8hS31Q1AfFfHO3S32Q2q!sG$:;!s<&Q2qO4O6!xO+;RS33Q!sO%2Q2rO3S34eQ34g01<dQ1BfJQ!#N$+2t!#;$,!te%35!uU$36Q1GQ2uQ33Q!tQ%GfIO3Q2tO2S37!xv,!xy7L!xo,!wi>g01=nS38!wt%g01>QS39!#4T,DO2S3:Q!#4L%]!#4L$3;O3O3S3<g01?4S3=Q!sh'Q!sc%3;g01?[S3>!s4$:Q11!uR%3S3?!sb%@!x{&!xiA!~~%!uZ&!v~$Q1]f0!#Hb%2l!vF%!s;,2lQ!v['BO3!~[/f0fJp,1B!xX1!sz+!#RV+!v}$O2Q36!xT$@>S3C!sJ5~!#4=$Ag01@ZQ1Bf!zU$GfKQ29fJ!x:/DO1S3EO5!~%%fGQ2~!x$&2jQ2nf0fJfKfAO3!z@02!y8/~!uK+Ff0O6i2<1H!sN$<Q2p!w?$u!v>+f0Q2sQ30!yk'X!tZ$8O1g01A\S3GQ1GO1S3HO2!s$$3!tf%!so5Q30f0!sE,f!sE%O2Q2s!sM$QO2Q2v!s1%!uG'zQ2}f0Q3Ef3!|`3O6Q37f0O6O8g01B<S3IQ2GQ1@O1S3JQ3J!~%$YQ1?Q3JO1S3Kg01BVS3LQ1BfKQ1\Q3FO1Q1GO4g01CVQ3!#Zh$3M!#Ut%Ag01D8S3Nf0O1!|B,HfJO3!ww%3O2i2=2bs!uK$=O2!|Qg!{b&3@Q3:O3S3OQ!{v6:Q2]O3O3!{[]Q3B!}D$!{f-!#;Z$!{M4K!{M>Q3F!sl'!#[0,I!sn%!xr&!sA0J!{N&!#Yv+NQ1[fO!#JS$\f0O1!y:'fDQ1]!sd-3D!zu&!#3L%Pf0!#5{%!sn$MQ1[fN!sn&Q3PO1O3!#:y=w!wSO2bQ2WO3Q3=!#:L+!w:A!w1029f0!}y/Q!s3,!{y%1127f0fMO1!w+929fK!sZ,!sd-K!zj'!sL&L!sL7S3RfLO3g01E5!vK$YQ1=O1S3Sg01Eh!s3$Q1ZfPQ1_fQ!wP'MO1Q1\!s~&M!st/T!s3/U!~h$FX!tR$=i2>1a!uF$>S3Vg01GE!s?%!tt%O1Q3SO4S3Wg01GlQ3VQ!s1$Hb!sL&!ta$I!tn%O4O3!tW$Q3Ug01JH!vr+!tA$K3!sw&UfM!~f$7O7i2?5lemm!#Lp$?f0fEO2!y9,OQ1_fP!y9+R!y91!}i_@!}[,!}a22]!}~$O3!#;H$g01KbS3X!#J-'1S3YO2!~$]3B!|4%!}{$f1!|&$O2Q!s{%!~$2O!#:OE3T!|t+!}3-fM!t#1Q!#:b229fN!y,/Z!sl+AQ3IQ1>!s%$Hg01L@S3[Q1Bg01MCS3\p,2fxfSg01NDS3]fTO1fRg01OYS3^O5S3_Q!sK'0Q10Q1=g01PdS3`Q29fP!tC/aQ1JO2g01QAS3bfTO1Q!sw%n010!s#$20000S3cg01RWS3dfRQ1\f1!yg$SYS3eQ1Gg01TVS3ffQQ3aO1S3gO1!uj%^O5!#fj%!yh'0!#gc,kO1S3hQ1cO3S3iO2S3j!|O$0Q1AfT!#>-03a!#<n$kQ3ai2@2hdn0112@!tq'!#ix$!t7:3Q1j!yP%l!t<&mO2S3n!t</3aQ3k!sz77Q16O1S3o!t&$0g01UjS3pf0g01W1S3qQ3oQ3mQ!s/&i!s/&!tL0SO1S3rO1S3s!tO$!sJ4TO1S3t!sB%2EQ3oO1S3uO3!s$%S3v!wl$WQS3wO3S3x!u^,2f!x8$yQ1ZfUf1!{'&000i2A1r!{0$A!vY%zO2i2B1R!{z$!{<$012;!zW%g01X1S3{!{&$0!s7&OS3|fOQ3ZO1S3}Q2sg01XlS3~Q27Q29Q3}!#^_-O2S40!#Gp,;O1S41O2S4!#r<%!z5%Q1J!ys1Q3X!#7#&40!{f4Q!{a$Q!{:03cQ!zG&!}=/a!#C&&43O1S44Q!zZ$f!zH03z!um&!uu2!#@;+MfOO3Q3ZO2S45!tZN!t>'Q!vb-Q3|f1Q2sQ!vP'f1!vO36Q!v<N6!#>d%!uC=!#>~$3}Q1AQ2{!#>T%7Q45f6O6!#Tj+45O2Q1LQ45!#Nh%!t~$!yh'SQ1[f0!#8C&1]Q43!#4z$!#sk/TQ1_!#wM&!#;;&!#==,S47!s3,!s`$!vg6!vd&VQ3]f3O1fU!uQ$!#4l2Q!#4g$S!t'/8Q1JO2Q3bf3!#4b$3!#4b2Q3dfU!y9148!y9&O1!ws8!xt,RfTO3Q48O2S49!x0/Q49!x13:!x1O:!x11!#4_'!#5P-3!#5P048!t6%;Q48!#5J>!#4}-3Q48Q4;!sU63oQ!#3D'!#3;$X!#3;-!#36+!yr,i2C2HN!s@$Ci2D2HP!s2$DfS!x|,RQ1[Q2g!x}-!#;0/O!x&,!#Ei-O1S4<!yk/SQ1_!sm13a!y]/S4=O3g01Z4Q47!#`P$4>g01ZVS4?!#=0%!s?%3Q3`!sJ'O2S4@!y\&R!y\/!#a;%4BQ10Q!sg,!ys$3S4C!zr>YQ1`Q1<!#8/&3!#~p0!s8/!s2'3r!#xD,4DO1S4EO!#y$24F!#:?$4GfX!{s8f2!tG4!#yz-2Q!s{7H!s{&IQ4G!|45X!|4129fV!vC/J!|CKUfWO3S4KQ4!vs$L!|F1L!|F3M!|FOM!|F%S4N!|I;!|A0!xc$O1S4O!|054JO1S4P!{r8[!{r5S4Q!{u1f1!y>&29f!#IO,!yJ&Rg01[9S4Sg01[ZS4Tg01\bS4UQ1BfWg01]hS4VfXg01^lS4W!vc$qQ1A!u5$!s0$Q29fU!wH/X!s>&!#pw+2EQ1AO1O3S4YO3!{y$_IS4Z!s0$`PS4[g01aUS4\!sX'!wi%TfVO3S4]Q4]Q1}O4g01boS4^O4S4_O3S4`g01d3S4aQ3wg01e;g01emS4bQ4bg01g5S4cQ1E!s%|GO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1g01h=Q!us%52O1S53O1S54!#4L,2S55g01iES56Q1D!x&$57Q56Q1hO1S58O4S59Q3qQ!y+$jMQ55Q1J!#Gg$kU!uv$FO1Q54O2S5:O4S5;!sT%Q!wV'l]S5<Q54!s{$JO1O4S5=Q2EQ4T!x|$5>O3S5?!#Na$p-!$79%Q3qQ2Fg01mOS5@g01n;S5!#tM$1ndS5B!s1%oM!sR$YO2S5Cg01onS5D!sh$GO2S5EO3S5FQ!s_$Q!s?&!u$%O2S5G!s9'FO2S5HO3S5IO3g020WS5JO2!#P8&O3S5K!#P=7N!#j,T3;Q3=Q2`!#j,&5L!#iK+!#k;l3:!#k;05Mg021CS5!t18f4O6S5OO7S5P!t\,!#t=EhO2Q2XQ3O!t6+QO8!#k`B!#R>$i2E4__p!#r9$E!xf,!#4V%l!#4J$5R!#D0&Df!wz$Sf3O2S5T!s:$h!#Rt%2!#8R%3!#40,5UQ35O2S5VO2S5W!#\=$5X!#|i0!#SA-!s+$Ef0Q1L!#7=$tO2S5YfWp,1Bf2p,2HBO5!#S]0Ig021gS5ZQ4_Q58O2Q!s1&7!|j%[eQ!#6D%!s<$9O4S5\eQ4S!|/$`Q5;Q5>!#_$34X!#J5&5]!x;$IQ!#cs-3KQ!#cf$Y!#R5%Q1GO4Q!#cY+Q!#cT%4[Q!#6K2VfXO3S5^Q5^Q1}!}u+29fW!vZ/_O6O3!#95%=!#Hx&f<Q1]Q5]!#T-%22kS5`Q5]O1O6!tr<!#=?%!v6$VfYQ!#9484JQ!#8c$Q4ZO3!u/14KQ4KQ1}O4Q4^O4S5aQ55!#:Z$2!ur=5ZQ5aQ5:!#f?$!u?'!wU1;O4eS5b!wU-!#4F'f!#Jz$A!x>'4!xI,!#4t%2O3S5c!sw1=O4eg023L!sv%O2S5dO6O6O6g023mS5e!sR+!#5z$59Q5?O3O4S5feS5gQ5fg0254S5h!si$!t&$XQ5aO3S5i!s['=!s/';!sm,!#6N'O3S5jO3S5kf0O4Q!tA%X!v'$kO4S5leS5mQ5lg026BS5n!#FG+ZQ3iO2S5o!#G435_!#G$15p!#W`1ZQ3mO2S5q!x]'_!#G%/5rO3S5s!sY2!#VI%bQ1cO!~4$tQ1fO3S5u!sO9g!sO+vQ1iO3S5wQ2@O2S5xO2S5yO2f7Q5nQ5sQ5yf6!s1$uQ5xfO!s1$wQ2@fNQ1cO4O4S5zO4!$2k%!t7$!um%!ze%Z!ze:5_!ze=!|b'!ze+{!~d%1S5|!vK/!vA%5ZQ5{Q4b!#;^&!vJ&!}3$}!s\%~!s\0t!s\-!#=g$3O1S60O1S6!#Qd&!sT,v!sT,58!sD&2@O2O2S62!s,%3eQ63eg026]S64Q5{fZQ3qg027eS65Q1Ag028ES66O2S67g029MS68Q1AQ66Q3hQ57O4Q3qQ67Q!s=,lQ5}!s=51bQ61!s=6gQ58O4Q2EQ67!zy&69!s,%:O3S6;eS6<Q6;Q5n!#8T&!#w4%S6=Q5YO2S6>!s@$!$'g,X!#4v,6?O2S6@Q1LQ6?Q1WO2S6AO2S6B!s\0!$;8-6CQ1!#Im,!#[b,9O1S6DO2S6EO2S6FO2S6G!z>%6HO2S6IQ5nQ!tg$!#@Z/!#nS>!#>/O5MQ!#=U93O6S6JO7!#=R+x!#<sG!#<e'!#<Q&0O2f1O2Q2|!#;f3Ef0Q5Yp,1B!#;P$!#yp/!ugy6J!$+XF!#~m/r!y^$!#?s%6K!v1-6K!v1Rf1!$+e%!#}p$!$+R$tO2S6L!v;8!v`$!z]'M!vG:O4S6N!y>$BQ6H!s/$@Q6A!v^y2\Q!y+1c!y+S2k!x}%m!uh:fZfYO2fZfP!u]1S6O!#w<H!#GgU2b!#Gg06!#F1Jb!yD4UO1O3S6Q!sq+R!v?CQ!#qI+Q!#Ex$6S!$8N$Q1WO!$2\/f0fZf5!$$`14!xa$GQ2@!s/$CQ6F!xjz!#I4D2!xI$!#JD-6TQ!#3Md2!$<1$6U!#3P>24!#6b+fH!#3S~!#3SNX!v8'3!$9,'S6V!v//!#4=Q9!#4=,!#4,UIf0!tZ$S6W!#40&6EO2!vp92!vp=O4Q1cO4S6X!#A&'!$Lr'29mS6YQ4Vf[!#A+96?!#A+<!#Jt$WfYO3S6ZQ6Z!#A8,6[Q52O2S6\!#l$$6\!#6J'!#<k,6YQ6[Q5!u\$]!sO&]!|[$!sO86!yr$^!sO&^!v-$O2!#@k%O2S6_eQ6_eg02;1Q6[Q3qQ65g02<:S6`Q1AO2S6aQ68Q!s4$Q52Q1t!#@%%!s=/3Q1W!s=560Q6E!#@@%aO1S6b!#uB%6cO2S6deS6eQ6dQ5n!{u,1J!vP7Yf[O3S6fQ6fQ1}Q1Ff0O6S6g!uN&gQ1CQ1MO1S6hO2O2i2F1x!xY$FS6i!t$$!t-;!sz,!#OB$!t#%j!t#&j!$@5+!sr$k!srJG!sm%l!sm&l!sm2m!smI4d!sm%n!sm&nQ!uU%!sm'o!#B,%pO2S6qO!$;1$2<YS6r!su,f0!#O6%F!t@/g02>1S6s!sN1S6t!t9&t!t90eQ6ieQ5nQ6kQ6q!t5%?CQ6f!t'9Q33!sB&S6u!sw&u!uy0eS6vQ6k!sz%mQ6pQ6vQ6m!s6%o!#;O%6rQ1}!t0:6s!sB&S6w!t0&w!u%3oe!#L'%!}|+!uv0@[S6xQ4Vf]Q!#ez;Z!#GD-y!~6=!wy'!~&+z!zb%3S6{!tm&{!tm0!xo36xQ6z!zB-3S6|!s_&|!vX0!s_:G!sZ%}!sZ&}!sZF!yt$3S6~!sZ&~!to1!#3%&O2S70eQ70eg02A`Q4Vf\!vO=Y!#jL,!#5\AXfZO3S71Q71!vX,!#3I21FQ6h!s=6!#Z#%1Q!sB6G!s=84d!sp%!#43&O3O2S72eS73Q72Q5ng02BiS74Q1Bf\Q6zQ68g02D1S75Q10g02E7!#fL&DO3S76Q3wO4S77O4S78Q1HQ!sb0Q!s]$Q76Q2gO4S79O4S7:!}h%7;!#][36y!#][&7<!ws'K!wv$!#vf1[!zQ-7=!s[+>!$>q$!#p~$S7?!#\r$S7@Q5n!xe&7<O2S7A!s{&7<!sX,S7B!#gv2!#f@O!#ekD!#dWK`Q2XQ!$K?'S7C!#dOJ!#>N0AQ5RQ!#c}%JQ5WO2S7D!#cQC5Yf\p,1Bf7!#cE5S7E!#k;7Q5@!#jP$g02F=S7F!s1&f!sK$DO2S7GQ5EO3Q5IO3S7HQ!#jK0!w-p!#Rj:OQ!#OD/!#j'@O!wJ$!#Bw'<!#P1+7I!wU^1Hf3Q6LO2Q1IQ5X!z8&J!w\D6M!w\@KO4!{6'JO2S7LQ5`Q7<O1S7M!$/8-!#e+$6zQ55O2S7N!sU&OO!$oF&7N!|R1Peg02GOS7QQ6zQ76O2S7ReQ10p-0g02HTS7S!~D'7O3g02I1S7T!~b'g02J5S7U!sI-S7VO4Q!sv&VO2!#{S,101S7WeQ78eQ5nQ7:Q2@!#3'%!~o+7?Q1HQ2!$$S$0g02JRS7XQ1Bf]!$I]%g02KRQ29Q1D!#fo%S7YO4Q2gO3O!#{#&;S7Z!#[j%7AQ7BO2S7[!t$/Q!s{%\Q1\!vg$!#g[$2gO3S7\O2S7]!$Cg/!{l1Q5B!s+$C!#s4%4dO2S7^O3!sE'EQ5HO3S7_O3!{p%!sf2!|O$Q7GQ7^O3S7`!|E&a!|E2S7b!|J~!|J/M!|J2!sM97CQ7IO7O8S7!#V6H8!|$/Q5S!|%&HQ7DQ7JO!#q/;f0!{u14!{u/Q5nQ2?Q7\Q1c!yX$!#Ov2!$m@$!$HPH!#73%:!$GmAQ2?f0!tS%i2G7!$ev%!s7$GS7dg02L2S7e!yi%7<Q1GQ7EQ7K!tq%g02MAg02MlS7f!#=o+G!}M&!$+g&DO2S7gg02NFS7h!#=j%7fQ3G!#s]$Nk!sb,!sZ&!$X]$!$'D,GQ1D!s<'!sv$iO<!v@bW!v@I7g!v@'!wu&GS7jQ1=!#4L%7>g02OMS7kQ1<f0O2S7!#JY%7lQ1]Q7>Q!$[R&S7mfWf1g02P7!#52&!#>]-\!#>]-n!#>]'oQ!t&%!s=$pO2S7q!t,$p!t,$o!t,$S7rO2S7s!zD&!sG1!$Kp$O2S7tg02P^Q7qQ7s!sL4Af0!#H|&DO1S7uO2S7vO2g02QG!sZ$qQ2fp-0Q7qO2Q1Y!s1%Q7qO3eO3Q7h!{|&1L!ss0L!s=%g02QmQ1Lf1f0O2O1i2H1y!sJ$H!sP&7pQ7p!xS&7pO2Q7rQ7vg02RK!t$'!s%/]!t40!s19]!sS&!s{$g02S1!t[+STQ1]!t[&4O2i2I1m!s]$Ii2J1n!s1$JQ7oQ7o!tb'o!um$!s1%Q7oO3eQ3HQ7ug02T!#FA'!#6V$G!{D$!tc86`!sv&3G!$Bf$!sI'!{J$7iO<OBO<O6f0O4S7wQ7tQ2<Q2>Q2BQ2CQ!$|/$27O2S7xQ!${|'27!z4%1JQ28!#400S7y!${?%!${g$27!${g+!tJ$1S7z!${a/!sh0!sF${!tF&!z`-|!tK,!}_-!tP$35!tP3}!tP0!sV&!tU5~!tU0!sm0121S80!tU'VO2S81!tP-V!tK+!#b|/000S82!tK1V!tF483!$~X0W!tF34!tF&6DO2S85!tF,6D!tF+!#]F/!tF$6!tF06D!tF57!tF0!#^011S88!#Bd+!yo&!#<_1^!#<h25GO3!#=<$89!#=<9!#=s%eO2S8:!s:'F!s[$!sX'!#=A'!#=>-HQ1AQ2Jf!s1+!#6m$f3!$uo%4!|X$4S8;!#fHv!$\62!$p@$!$ZL$SO2S8<!$pK$8=Q!$oj%8>Q2X!$}L+!#8]A]Q2d!t3&8>!$]:$!#cT%7S8?!#?gC!t&?8=!#l608@!#@^Z!#uk86O6!tOB<!%&W,!%A9%2S8A!t_+B!#A[D2^!v_M!$k_-8AO3!vj0CO8!$5PLK4__x!$iw$Ki2L4__x4!s4$L!s+$E!|-3!#<E&f0Q5VO2S8Df!#4E$f1Q1]Q8D!#;T+8E!#7s%29f!$>#,S8F!#oU$8GQ1Hf6Q1If5f4O2S8H!#<M$1If3f4!s|%4Q1]f3Q1^!s{'I!#D&1!#D01!s+$K!s+$L!#M<'!#Ac+fhO2fhfg!#>1%=O2S8Jp,1Bf;fCf^O8!#C2&M7__sat2!$j?$Mi2N!s7&!#q;$Ni2O!s7&!#j=$Oi2P!s7&!w4%Pi2Q!s7&!w?%Qi2R!s7&6!s7$Ri2S!s7&7!s7$Si2T!s7&!tV%Ti2U!s7&!#FB$Ui2V!s7%3!#Aj$Vi2W3Hx!s3%WO2i2X2Hx!x%$X!#;=$O8O4O4Q7LQ!#OY&7P!#L?;OO1Q!#M'/S8KeQ!#Nv+Q76O4S8L!#OP%Q!#OK+9O3!sN0U!s?-S8M!#OA'8M!#OA38NeQ7:!#bo&g02T]!sn+3qQ65!sq%O2S8OQ77Q3qQ8OQ79Q2EQ8O!$'t%8PO4S8QeS8RQ8Qg02UfS8Sp,2fxQ1Bg02W2S8TQ4oQ3qQ10Q3w!s/,2EQ10!sn'U!s>$?Q66O1g02XFQ5:O!$JQ$!s;%O1O3S8VQ6:Q6cQ8Pf^!#`{37=!#`o%S8WQ4Z!#`p6Zf\O3S8XQ8XQ1}O4S8YQ4^Q4F!$QV%4F!%O7&<Q4FO2dO3S8Zf]Q3^g02YKS8[Q56Q4HO1S8\!vF$6Q4c!#I\$!s4,!$E8%1S8]!s<-GO1S8^!s7,4dO1S8_!s7-eO1S8`!s7-fO1S8a!s7-gO1S8b!s7-hO1S8c!s7-iO1S8d!s7-jO1S8e!s7&6!tu-4lO1S8f!s7&54!s/'5!s/%g02ZTQ4bg02[\Q5:g02\dQ41g02]lQ27g02_4Q5:Q6!$Jf$8gO2O2Q56!$Ra'1O2Q8gO2S8h!t&2!tM$q!vR/4r!s40s!s40t!s4+58!s=-v!sK0w!s40x!s40y!s40z!s40{!s40|!s40}!s40~!s4/50!s401!zl%!zi$3!s$ES8i!sEAj!$72$`<S8kg02aB!$N6'Q8h!#tp$8k!{{%lQ1EQ60O1S8m!t`$!#uu1!%\5C!s%~!s%7P!$[22!s$1S8n!sGA!s$ES8oO1!#xc8CQ!t,$!#xh6!#l%7!%H{$3Q!sx$1S8p!#li<!sB8G!s=84d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!zp&!#t,,!s$`S8qQ3qQ75Q76!s/,2EQ75!#4V$rO3S8sQ2E!#?C%75O2O1S8tQ8r!tk$5!s%'6Q1AO2S8uQ6`O2S8vQ66O2S8wQ68Q!s4$!s/$uQ6`!uF$6!uF$5Q1JO4!#gA$5:!#5z%w!tJ%xO9S8yQ5kQ2f!$+~$bHS8zQ2G!$ML$2S8{!sz$!s9+Q!sU$O4S8|!#Xn$8{g02cQS8}Q1BQ!#@d$2gQ8UQ8Vg02dRS8~Q4F!#@0$g02e^Q1AQ8WO2S90Q8PO5S91Q!$Ne&8Q8|O3dQ2hg02f>S92Q17f0O1Q17!$U%$!$IB$7f2O1f1f0!$R>'7kf3f2O2!s/%!$Q>$9!$f|%!sI,!$CM$!s/$0O2!sc&7f3O1!sA$!sV&S94Q9!sB'4O1!t$$!sB&g02f\f2!tJ%f0n20!#Do&12!s-%0i2Y2b!#[/$Yi2Z2b!$Zk$Z!s+$JS95Q!uM494pB112Y!s+$Z!s+$JS96f0Q1<Q4GQ1\Q4FO1S97!#\=%4F!#]5+k!sK%!uO$Q1<Q97O2O3d!#cH%<S98f4f3!u&&L!%,h02g@S99Q4Vf_!#~k97n!#~_B[f]O3S9:Q9:!$&9,9;g02hES9<Q8yO1S9=!wt%HQ!%&]&Q!%&X$2iIS9>g02jQS9?Q6:g02kYS9@O2S9AQ9=O2O2Q3wO3S9B!$O0%!$lQ$a!xV'C!#N:,A!uN%l\S9DQ1Bf^Q9;Q8yO4!$rT1_Q8Zf^Q3^O5S9E!$qR-\Q5ZQ!u5$m`S9F!u5&GO2O1g02nbS9HQ9;f^g02oiS9I!sG&J!$xZ'O!$m{/!$t$/!w2%`!$&w<]!$&wL\f^O3S9KQ9!$[N-9LQ!w10!vR2b!vR'M!vR2Q!vM%_Q9L!vM7`Q4Gf_!vM&N!vM5LQ!v@%Q9HQ9Lf_Q!v-:!$w-=aQ4Gf`!t1&O!t1-4IQ3df`!$u23^!#Tw,9P!$u2J]f_O3Q9PO2S9Q!$u//9Q!$u/19R!$u/M9R!tM$3S9S!$u/F9P!t|%S9T!$u/49PO1S9U!$u/7c!$u/59V!t~%W!z5,f0!z10b!z1=_!z1M^f`O3S9XQ9X!z1/Y!z1@d!z1'Z!z19aQ9Y!z17bQ4Gfa!x~&[!z15Y!z1/Yfa!z15!uu,c!uu=`!uuM_faO3S9\Q9\!uu/]Q9=f1!uu51Z!#:%$Q1Zfe!u{'^!u{9bQ9]!u{7cQ4Gfb!u{&!%3t+1!u{']!u{/]fb!u{3!|~>eQ4Gfd!t%&`!|~4d!|~4b!|~/a!|~KafcO3S9bQ9aO2S9c!}%1c!}%3d!}%Od!}%'e!}%Ha!}%'f!}%6aO1S9g!}%8g!}%7h!t~%i!}%0!z+%e!z+:9a!yx=9bQ9b!yl/jQ9=f3!yl86!yl'h!yl'k!yl9eQ4Vff!{b=c!{bMbfdO3S9lQ9l!tt/m!zs7fQ4Gf!wY%S9n!s=+4!zs'm!zs/mfe!zs4!ui57!ui'i!ui'o!ui9fQ4Vfg!ui=d!uiMcfeO3S9pQ9p!ui/q!ui7gQ4Gff!ui&r!s=+5!ui'q!ui/qff!ui1!}\>iQ4Gfh!t#&s!}\4h!}\4f!}\/t!}\KefgO3Q9tO2S9u!}Y1u!}Y3v!}YOv!}Y'w!}YHt!}Y'x!}Y6tO1S9y!}Y8kf!uf$z!}\3{!u%%|!}\0!yr29!yr$9zO3S9}!yl9iQ4Vfj!yl=g!ylMffhO3S9~Q9~!yl-:0!yl7jQ4Gfi!xk%:1!s=+8!yl&:0!yl-:0fi!yl2!u5+jQ4Vfk!u5=h!u5MgfiO3S:2Q:2!u5/3!u57kQ4Gfj!u5&4!s=+9!u5'3!u5/3fj!u5/!{y>mQ4Gfl!s}&5!{y4l!{y4j!{y-:6!{yKifkO3S:7Q:6O2S:8!{|0:8!{|2:9!{|N:9!{|&::!{|G:!%Ie$1S:;!{|5:6O1S:<!{|8o!#:W5:=!t~%>!#:W0!y>$lQ4Vfm!y>::6!y2=:7Q:7!x~/?!x~7nQ4Gfm!x#&@!s=+<Q!$yY'n!zb=k!zbMjflO3S:AQ:A!tb/B!z,/Bfm!z,1!tx0oQ4Gfn!tx&C!s=+=Q1\!#oN$:DQ3df!%H6$!$Nx1l!z+/E!$~a'J!z1=!u96kfmO3S:FQ:F!%,h-:EO6S:G!zI1G!zI3H!zIOH!zI'I!v%&S:J!$4-'!v4%!ux3!wr%o!y>;E!y>>!uG&!wZ+KQ8\!wZ+KfnQ8!x%$L!w]9pQ4Gfo!w]&M!s=+>Q!wU%o!wU7m!wU/N!$;p&:O!$J6$:P!w[NlfnO3S:QQ:Q!w[0NO6S:R!w[1R!w[3S!w[OS!sZ%TO3S:!%Ri$!}|'ef0O1Q:J!%WT%:P!t}$!vD0qQ4Gfp!vD&V!s=+?!vD&p!$Jc%!umLmfoO3S:WQ:W!%541n!vz,O6S:X!uy1X!uy3Y!uyOY!zV'Z!uv+012;f0Q:OQ5`Q:OO1S:[O6!zc'!x~::OO1Q!vh%\!yl'95Q!#_D'IQ:!$D\&4H!#_<2I!#_<':D!#_</!#>|&!#{g$H!#{g,HO2dO3Q:D!%q{%=Q:DQ1=!wj2sQ4Gfr!wj&]!s=+Af0Q3dfr!#:a3p!{+/^!#:a'S:_!x5LofqO3S:`Q:`!z|0^O6S:a!x%1a!x%3b!x%Ob!x%%!uT&cO3i2[1b!x-$[S:df1Q4If0!x$+!us'rQ4Gfq!s\&e!s=+@!#=n%q!v34o!v3/f!#=nA!v06nfpO3S:gQ:g!v00fO6S:h!v01h!v03i!v0Oi!{3'!#AD$O3g030lS:k!#@r:tQ4Gfs!v&&l!#@r3s!v&4q!v&/m!y7-n!#@uApfrO3Q:mO2S:o!uj1o!uj3p!ujOp!uj'q!#@rGm!t1%rO1S:s!#@u5mO1S:t!#@u7v!#@u6u!sv%v!#@u&fAQ5n!#32&!}$-!vp&rQ!|Y;33Q:`Q:^O2S:w!v?1w!v?3x!v?Ox!v?'y!v?41ZfA!%>v$:z!vI5^!xJ'{O3S:|!s]3!x9$}!vS$^O1S:~O3S;0!vV01ZfC!#SX&u!v\6;1O2S;2O2S;3f0Q5nQ:|Q;2g031FS;4!t:+!%?%$3h!&ZP+3h!$2?$;5Q3oeS;6O2S;7!#>t+s!#>t:^!#>t=!#4b%!#>t&;8g031dS;9Q8jQ;!#GD%Q:_f=Q;6O1S;:Q2fQ1=Q:_O2S;;!&$z';7Q:_!#7?+n!u?$YQ1=!#b5$!w,029fr!|c-;<!t5%!#:#%[S;=g032!$R#$=!sd$!sg/:m!%xD&:r!$W3&=!w&%Q1\!&-mo!&7Q,!%{v&3=Q3<!$WTA!u=$!&7<>2l!u9'3AO!%{V2sp!%{V3O8S;>Q1ZfB!zy%;?!&58$\1A!sG$\Q5nQ;0Q;1Q!yY5l!yY-l!yY&@!yY%AO2S;B!yY&;8Q!xe&A!xe'~f=Q;AO1S;C!xe'~O2S;D!xe,BQ:~!xe,t!xe2;<!xE/E!sk'tO2S;F!uG&mO2S;Gf0O!$A#$\!|]%f;f1g033Ef1Q3vQ3vQ2hf0O5O2i2]2Hr!sz$]!s+$AS;HO4O4S;IO4O4i2^3Hms!ss$^!#?:$!s2%i2_4__rc!s4$_!sa$^i2`4Hinv!s4$`!$W/$n211100001012!#3i%!sF$<i2a3Hf!tJ%a!sSEb2H!%xW$b!sRC!#6G%!sL&0!sL-12F000i2c1e!u-$ci2d4Hsok!s4$di2e3Hfb!s3$ei2f3Hv!s3%fi2g5Hpin!v#%gi2h4Hsc!$D2$hi2i3Hs!v$%ii2j2K!&Gk$j!$iz$34PS;JQ4RO1S;K!%P~,!%_@%Q!%^s-2gQ!%^n2;L!$#_'3S;MO3S;N!$rY'!$JK+7b!$hMLg034iS;O!$NP8LO6S;P!$O6Y!$c#E!&R<+;QQ5OO7S;R!$j+\!$PO95O6S;SO7S;T!t&+!%]6$!$s8Ni2k4__p!#=2$k!w605Rg035MS;U!#6,$S;VQ!$Ni%!#73$f2O2S;Wf3O2S;X!sB'Df2O2f5O2S;Y!s7$!%]]&3Q1XQ8F!#O`&;Z!#5+%!#;7'!s+/!$tE1!s+$kf0Q5YQ1IfWfVO2!%]Q&fM!$k_$!$L_$!$k_'[eQ!%\{2;MQ!%X^-!z6,f0Q;JQ5cO1!%X@/;LO4eQ!%X3&Q!%X-6;NO3O4S;[eS;\Q;[Q!%X%$!%Wt';LQ5jO3S;]!%WV2;]O4S;^eS;_Q;^Q!%Oq'6>Q6IQ!%Gm7!%EM&!${X:Q5EQ5I!$[V3!$[T2!$[O/2Q2JO4f!$kO'O4!$[OB!|d:6PO6!${u\!%@KF!#;[$jO2S;!$Z5&!$XQ-!$['U;`Q2dQ!%GH+;a!su+6R!|YS!w\,6SQ!|C'!$|t$1If1!&{X&Lf3Q1!%A#$Q5U!$d$3!{h;!$Vq0ZO2fYfZf5fPfV!#;Q%!%AD+!%A?%!%>k%Q6deS;bQ6dQ!%0J&Q78Q!%/;'7<Q!%-5$7AQ!%,o,!#6wXQ!#6VD!#5bD!#5$,7C!wMT!#4x4;VQ;XQ!#4=%JQ;Z!#3{W\f[O2!$xZ&fR!#3{5S;c!}W3!}Z57`Q7H!}ZTIQ1Af3O2!}a1S;d!wVe!}K:;Q!$arDXQ!}@-S;e!xGDa!t[[S!$~S0!%/?$!y/PK!}\3!y/%1HQ;WQ1If2!v}$2S;f!$aZ%WO2S;g!$b-%!}l$tO2S;hO!&v_']f4!#UL%5!#Kg+!#:~'i!%7W,;j!z/8!z57K!~N+6Mf[!z-,fX!z0%8!z01k!$_o,7PeQ7ReQ!%-W<!%,`$7[Q!%,&1!ze6!$n[&8:O3Q7a!%+lB!$n_%gO2O3Q!%,C+!$nS6!zsg!z&P7c!yBS!y90;fQ!xv$!#@m%3O2Q!xt%!%4Y&;iO2Q;j!#3\9!xS8f0!xJ7!#@Q1!%,2&7dQ!%'V0;cQ;kQ!%$a$!%$/$Q!$yk47xQ7yQ7zQ7{Q7|Q7}Q7~Q80Q81Q82Q83Q84Q85Q86Q87Q8!#Q1'!x{7!xK&fO2!#4s+!$t%-!sU28:Q!$tw+!xp7!$stD!$qtD!#?m98@!#?m[!#IPE8!#T{'!$q5/8C!#4;WL!w:08EQ8G!#>w-!#>/-5O2Q8HO2Q!$nkNf0fhfgQ!$nL/!yy/M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!$@1&!$m%88KeQ8LeQ!$kN0Q8QeS;lQ8QQ!$jf+Q!$ja72g!$ja/;mQ!$j=0!$i{$!$iW'!$i=%Q!$i8%FO1S;nQ8jQ8lQ8mQ8qQ8sQ!$T:$8xO9S;oQ;]Q2fQ!$Rw3!s@$O4S;p!#nB$8{Q!$Rr1!tZ%!$RL/;p!$RL$Q!$Nb<Q99Q9;Q9<Q;oO1S;q!$M]7Q9>Q9AQ;q!#[5$wO3S;rQ!$M/3Q!$M&,;o!#}v'!$Ln7Q9F!tA&s!#x/&9;f^Q9I!s=&tO!$L_H9LQ!u+0;rQ!$KD?!tg/!$K07!t_-Lf_Q!tW:!$,W5!$Jt0GQ!$Hx+!$G`:9Y!u25!$FE>!u2/!$F17!u2-Yfa!u25!tF']Q;q!$E&,;rQ!$Dh?!tF/!$DT7!tF-]fb!tF3!vJ7`!vJ2!$BA'!$A%49jQ;q!$@:,;rQ!$?x<9m!t|0!$>]7!t|-mfe!t|4!t4,!$>C;9q!t40!$=$7!t4-qff!t41!v07s!v02!$:p'!$9U4;rQ!$9A<:0!tj/!$7~8!tj,:0fi!tj2!$7~,:3!sr0!$6c7!sr-3fj!sr/!u\6!$6O0GQ!$4P+!$389:?!tP0!$254:B!tP/Bfm!tP1!s]%!$,x-97Q!$-K+;u!$-KD:KQ;n!#gr$!$,O1!$#;/97Q!$&k7;u!$&k5!$&W/97Q!$$U7!$$M:97Q!$$;,8!#i<%8ZQ97!#i<'97Q!#|9$G!#|9,!#{}0GQ!#yf'Q!#ya4!#yM0GQ!#wN+!#v3FGQ!#te+;3f0Q!#iM$pB!#iF2!s+$!#i>%!s+$`!#h5Ga!sLH!#i%c!tl$!#h0$d!s+$!#i6$!'4x$g!s+$!'2r$ii2l3Kn!#hO$lf0O1n10212[12A01021112c1112J!sU$[!s+$A!$?l=UQ3]Q2gO1fT!vf$!wS-10Q1=Q4BQ3b!sH$!sP'!&Sw4T!#s{04A!$@'JQfSO3Q4AO2S;v!#zs/;v!#zs1;w!#zsM;w!tM$3S;x!y4'!#~4>4!#q{%S;y!#~144AO1S;z!#~17W!#zS6{!#?/0e!s/$C!s+$D!#{?+RQ1[Q3w!t}$!&[z5!s@'=O3Q4>Q4@Q!&Zs'!&ZeT!'Uk04DO1S;|!$|G3;}!&YL$;~!&ZIO!s%+2Q!s{6<0!s{%<1Q;~!wv2!&XJ84P!wJ24OO3Q!&W[54RQ5gQ5fQ5mQ5lQ!&@<'5qQ!&?i05oQ5rO3S<2Q!&>F+!s3$f6Q!&>%3qQ!&=&1oQ5~O3Q!&;b%<3eQ<3eQ!&;]+!&;+3!&;C6h!&;C$!&:a%<4O3S<5eS<6Q<5Q!%yO$!#b}$8R!#J?78UQ8VQ<4!#Iy7;}!w_&!x1$!$7i%;}!#z^$<7!#J;-<0O1S<!%08,!%4M,!%4@'!%48'!%40'!%4$'!%3x'!%3p'!%3h'!%3`'!%3X4!%3P+!%2C&54Q!%/MA<9!#L,:<:!$x;%!#L,3!s@$O4S<;!#L,:!vf%8~Q;}!vl&!$wg&<<!#LA,<;!#LA&!$<R+;~Q1\Q;}O1S<=!$&'%;}!$<Z1;~!$<Z'<=!$<Z/S<>!#M4D<:O1S<?!#M4<?Q<4Q9@O2S<@Q<?O!#M?'<A!#M?@<:!$L73_Q<7!$sC&<B!~L/!#MS,!t`%C!#MS2!s=%D!#MSL!uK0<A!#MS@!t{6`Q;~!$qq&<!#OP5LQ!ts-Lf_Q!tk:!$qq?;~!$qq&<F!t1-<1Q!$ou89U!#4Z19TO3Q!$o-%<G!#NL;!v'4!#NL>!v'6bQ;~!$mk&<H!v'5Y!v'/Yfa!v'5!tZ']Q<?!#N`,<A!#N`@!tZ6cQ;~!$lJ&<I!s=+!#Nt,!tZ-]fb!tZ3!$lJ?;~!$lJ&<J!wW2!$jK79g!wW3fO3Q!$i\%<K!#OY5<?!#OY,<A!#OY@!uu6fQ;~!$gL&<L!s=+!#Om,!uu-mfe!uu4!tH,!#Om>!tH6gQ;~!$f'&<!#I-+!#P%,!tH-qff!tH1!$f'?;~!$f'&<N!w=2!$d/79!#An29xO3Q!$c=%<O!#Pf2<A!#Pf@!uc6jQ;~!$az&<P!s=+!#Pz,!uc,:0fi!uc2!#Pz0!t-6kQ;~!$`s&<Q!s=+!#Q6,!t--3fj!t-/!$`s?;~!$`s&<R!vi1!$^t8:<!vi2:;O3Q!$^,%<S!#Qs:!uI6nQ;~!$]>&<T!s=+!#R/,!uI-Bfm!uI1!sq0oQ;~!$\7&<U!s=+=Q1\!#?8%V!#RK,<W!#RK1!sY3!#RK$<8!#RK7!sP'pQ;~!$Xt&<X!s=+>Q<V!#R_8<W!$VL?;~!$VL&<Y!s=+?!st$!#RsA!tL4!$T06<1Q<V!#>T%<0!#>T1<1!#>T+V!$T0<<0!#CE+<0!$T0$<V!#Sr'<V!y%$!uN0sQ;~!$T0&<ZQ:c!$>@'<[f1Q<1!$QX7;~!$QX&<\!s=+@!zS$!#TY=!sO'tQ;~!$O<&<]!{;2!$M=7:t!{;3sO3Q!$LK%<^!#U>6<Z!t#+A!t#$!$J}4:zQ:~O3S<_!s:-}Q:{O3S<`Q;1O2S<aO2S<b!$It$<_Q<a!$C<%!$ID'!$Bi$<9!$HP,~Q;:Q!$BW-7!$BW1;EQ;FQ!$DH$!x6$\!t,$`!$DC+!$Cp1<9!$Cp,_Q;CQ!$IE-B!$IE1;=Q;>Q!$C-/!$BT%<c!#X,~!#X,~!#X,H!sp$j!#]f$KQ!$8b$!$80$!#M@$!$1?-!#pY9!#n_$!#M@<!#L~0!#IE$dQ!#K4=e!#p;:!s@$O4S<f!#p;@!#Jx0f!#Jx%!#J,GeO1S<g!#J,;<@Q<g!#Iz,h!#IzAe!#8s'!#If<!tA$i!#If3!s=$j!#IfM!u+/<h!#IfA!tg-!#IR8i!#IR0j!#IRJ!#I>/;~!#I>,!#Hm>!u23!#Hm?!u2-!#HY8i!#HY0j!#HY<g!#HY-h!#HYA!tF-!#HE8i!#HE0j!#HEB!#H1/;~!#H1,!#G`8g!#G`-h!#G`A!t|-!#GL8i!#GL0j!#GL7h!#GLA!t4-!#G88i!#G80j!#G8@!#F|/;~!#F|,!#FS5h!#FSA!tj-!#F?8i!#F?0j!#F?=!sr-!#F'8i!#F'0j!#F'>!#Eo/;~!#Eo,!#EF=!tP-!#E28i!#E20j!#E22!#DC/<=!#Dn-k!#DnHd!#Dn7!#C40=!#DZ9k!#DZ5!#DF0=!#DFQ=!#DF,<>!#=q%<7Q<=!#CG+=Q<[f1Q;~!#Bt,!#B`/;~!#B`?!#BL/;~!#BL,!#A{E;~!#A{,<bf0Q!#?4~!#?4~!#?4O!#p4k3w!#p4B3w!#p4$3w!#p43!#nG8;z!#G>1;yO3Q!#mX?n0112[01!%wQ$f4f2O2i2m3Hg!$]<$mQ3}f6O6Q3fQ3}O1g035jQ3}!$@?%!'ow'gf9O!'`V0!&qJ^!&ju9TQ6VO7S<l!$8:'<l!&pTGHQ6UQ!&iO$HQ!&mN$1O2Q1If1!&kG$!&2T-7f0!&iU,>O!'rF4!%&+-fN!$g6'YO2!#H1'!{a%C!s2-D!s2%i2n3Hr!z$%ni2o2HF!s2$o!w5'!yL<JQ3]fKO1fI!yK93`Q2qQ!'Tf&K!yR$fK!#v_6IQ!%+A1fG!u;/!#vf+fQ2rO1O!'bJ;;5O!'PW$0Q1AfK!$mA1qO2O2S<mQ2q!'b'C;@!sp12qQ<m!'Sf8!#F2,!'`u$;@!s/'5Q!'a/-3s!$j],s!#R^$!sF0t!sF-t!sF&!'aK'!#G+%!|['yQ1ZfL!#wG4!|j2i2p4Lil!#3\$pi2q4Lai!s4%qi2r4Ln!s4&ri2s3Lh!$fa$si2t3Lw!s3%ti2u3LI!$>H$ui2v5Lstrm!s5$vi2w3LH!yb%wi2x3LP!$>A$xi2y2LW!s2$yi2z2L!$>k$zi2{3Ls!+1e${i2|2Hk!t|$|i2}3H2!#5|$}i2~3H1!s3%~!#3#-i304HmappB0130i312Hn!s2$1i322Hg!s2$2i332Hc!s2$!#:}$Ji341!t7$34i351!sN%!'~b$Ii364regs!s:$!}^%@o").
Qed.

(* [comment removed for export] *)
Lemma hl_loop : forall (hd : bool) cnt regs m (g : Z -> Z) k n,
  k = Z.of_nat cnt -> 1 <= k <= n -> n < 2 ^ 31 ->
  cells s6u_segs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) ->
  mapped m B (2 * n) ->
  getr regs (hlRP hd) = zw (B + 2 * k) -> getr regs (hlRN hd) = zw k -> getr regs 10 = zw ws -> getr regs 20 = zw 3 ->
  exists R m', msteps s6u_segs (mkst regs (hlPC hd) m s6u_rom) (mkst R (hlPCX hd) m' s6u_rom)
    /\ cells s6u_segs m' B 2 2 n (fun i => if i <? k then shv (g i) else g i)
    /\ agree_out [(B, 2 * n)] m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HB HFW.
  intros hd. induction cnt as [|cnt IH]; intros regs m g k n Hk Hkr Hn Hc Hg Hmap HP HN H10 H20; [lia|]. open_fw.
  destruct (hl_step hd regs m g k n Hc Hg Hn Hmap HP HN H10 H20 Hkr) as (R1 & Hms1 & A13 & A12 & Hfr1).
  pose proof (shv_range (g (k - 1)) (Hg (k - 1) ltac:(lia))) as Hsr.
  assert (Hc1 : cells s6u_segs (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1))))) B 2 2 n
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
  - assert (HP1 : getr R1 (hlRP hd) = zw (B + 2 * (k - 1))) by (destruct hd; cbn [hlRP]; [exact A13 | exact A12]).
    assert (HN1 : getr R1 (hlRN hd) = zw (k - 1)) by (destruct hd; cbn [hlRN]; [exact A12 | exact A13]).
    destruct (IH R1 _ _ (k - 1) n ltac:(lia) ltac:(lia) Hn Hc1 Hg1
                 ltac:(apply mapped_wbytes; exact Hmap)
                 HP1 HN1
                 ltac:(rewrite (Hfr1 10%bv eq_refl); exact H10)
                 ltac:(rewrite (Hfr1 20%bv eq_refl); exact H20))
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
  getr regs 8 = zw S /\ getr regs 2 = zw (sp - 96) /\ getr regs 18 = zw (S + 5932) /\ getr regs 19 = zw ws
  /\ getr regs 20 = zw 3 /\ getr regs 21 = zw 32 /\ getr regs 22 = zw 2 /\ getr regs 23 = zw 261
  /\ getr regs 24 = zw (ws + -262) /\ getr regs 25 = zw 1.
(* 1.4 UBSan: s7 = 261, s8 = w_size - 262, s9 = 1 (1.3.1: s7 = w_size - 262, s8 = 261, no s9) *)

Lemma LREGS_via : forall regs R (l : list reg),
  LREGS regs -> (forall r : reg, reg_in r l = false -> getr R r = getr regs r) ->
  forallb (fun r : reg => negb (reg_in r l)) [8; 2; 18; 19; 20; 21; 22; 23; 24; 25]%bv = true ->
  LREGS R.
Proof using .
  intros regs R l (A8 & A2 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X18 & X19 & X20 & X21 & X22 & X23 & X24 & X25 & _).
  unfold LREGS. rewrite !Hfr by assumption.
  split; [exact A8|]. split; [exact A2|]. split; [exact A18|]. split; [exact A19|].
  split; [exact A20|]. split; [exact A21|]. split; [exact A22|]. split; [exact A23|]. split; [exact A24|exact A25].
Qed.

(* [comment removed for export] *)
Definition LP : list (Z * expr) :=
  [(8, EVar 32); (2, EVar 33); (18, EAdd (EVar 32) (ELit 5932)); (19, EVar 39); (20, ELit 3);
   (21, ELit 32); (22, ELit 2); (23, ELit 261); (24, EAdd (EVar 39) (ELit (-262))); (25, ELit 1)].
Definition LB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537)].

(* [comment removed for export] *)
Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(* [comment removed for export] *)
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25).

(* [comment removed for export] *)
Local Ltac trim := clear MEMCPY MEMSET ADLER HROM.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition moreof (s : deflate_state) : Z := 2 * ws - ds_strstart s - ds_lookahead s.

Lemma h_noslide : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) ->
  ds_strstart s < ws + (ws - 262) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x1b0)) : word) m s6u_rom)
    /\ LREGS R /\ getr R 9 = zw (moreof s) /\ getr R 11 = zw (ds_strstart s)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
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
  symex_reg HR (9%bv : reg) as A9. symex_reg HR (11%bv : reg) as A11.
  unfold moreof. rewrite szwrap32_small in A9 by lia.
  split; [rewrite A9; f_equal; lia|]. split; [exact A11|]. fr_weak Hfr.
Qed.

Lemma h_slide : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) ->
  ws + (ws - 262) <= ds_strstart s ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
    /\ LREGS R /\ getr R 1 = zw (addr! (AddrU.f_fill_window + 0xb8))
    /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart s + ds_lookahead s - ws)
    /\ getr R 9 = zw (moreof s)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HW HK HL H10 Hsl. open_fw. open_wf HW. open_lregs HL.
  destruct HRI as (Hz & _). trim.
  cellS Hz dsl_strstart C172. cellS Hz dsl_window_size C104. rewrite Vwsz in C104.
  cellS Hz dsl_w_size C80. rewrite Vws in C80. cellS Hz dsl_window C96.
  run 30%nat [false; false; false] [RVal (EVar 42); RVal (EVar 39); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 34)]
      [(10, EVar 41)] [(41%nat, 65537); (42%nat, 65537)]
      [ds_lookahead s; ds_strstart s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (9%bv : reg) as A9.
  split; [exact A1|]. split; [exact A10|]. split; [exact A11|].
  unfold moreof. rewrite ?szwrap32_small in A12 by lia. rewrite ?szwrap32_small in A9 by lia.
  split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|].
  split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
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
  getr regs 1 = zw (addr! (AddrU.f_fill_window + 0xb8)) -> getr regs 10 = zw W -> getr regs 11 = zw (W + ws) -> getr regs 12 = zw n ->
  0 <= n <= ws ->
  let w' := arr_blit (ds_window s) 0 (ds_window s) ws n in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0xb8)) : word) m' s6u_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w') /\ LREGS R
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg MEMCPY PV2 ROM_local.
  intros regs m s n HRI HW HK HL H1 H10 H11 H12 Hn w'. open_fw. open_wf HW.
  destruct HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  set (bs := fbytes (arr_get (ds_window s)) ws (Z.to_nat n)).
  assert (Hrd : rdn s6u_segs m (zw (W + ws)) (Z.to_nat n) = Some bs).
  { subst bs. apply (cells_rdn s6u_segs m W (2 * ws)); try lia. exact Hwin. }
  assert (Hlen : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  destruct (MEMCPY m regs W (W + ws) (Z.to_nat n) bs (zw (addr! (AddrU.f_fill_window + 0xb8))) Hrd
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
  - pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window s)) 0 bs Hwin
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
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_match_start s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_strstart : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_strstart s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_lookahead : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_lookahead s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_block_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_block_start s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_ins_h : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_ins_h s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_insert : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_insert s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_high_water : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_high_water s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
(* 1.4: slide_hash ends with the store of slid.
                     (the slid landing, p17): slid is the layout's cell 59 and the model's slide_hash ends with
   `set_slid .. 1`, so the store updates the model state. STATEMENT CHANGE: `set_slid s v` here, and hx's post *)
Lemma RI_slid : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_slid s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.

(* [comment removed for export] *)
Local Ltac cstl := intros; unfold CSTL in *; dsred; assumption.
Lemma CSTL_match_start : forall s v, CSTL s -> CSTL (set_match_start s v). Proof using . cstl. Qed.
Lemma CSTL_strstart : forall s v, CSTL s -> CSTL (set_strstart s v). Proof using . cstl. Qed.
Lemma CSTL_lookahead : forall s v, CSTL s -> CSTL (set_lookahead s v). Proof using . cstl. Qed.
Lemma CSTL_block_start : forall s v, CSTL s -> CSTL (set_block_start s v). Proof using . cstl. Qed.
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
(* [comment removed for export] *)

Lemma sl2 : forall regs m s1,
  RI m s1 -> CSTL s1 -> LREGS regs -> BSI s1 ->
  0 <= ds_match_start s1 < 2 ^ 32 -> ws <= ds_strstart s1 <= 2 * ws -> 0 <= ds_insert s1 <= ds_strstart s1 ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0xb8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x124)) : word) m' s6u_rom)
    /\ RI m' (slide_fields s1) /\ CSTL (slide_fields s1) /\ LREGS R
    /\ getr R 13 = zw (HD + 2 * hs) /\ getr R 12 = zw hs /\ getr R 10 = zw ws
    /\ getr R 11 = zw (ds_strstart s1 - ws)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HUB PV2 ROM_local.
  ltac2:(KReplay.run1z (kr_t_FillWin6uA ()) [] "#3g]p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g000Pg001<S10g001ZS11g002?S12g002dS13O1O1S14O1S15g003IS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003lS1?Q!sv&8!sd%@O1S1ApB1000S1Bg037GS1Cg038gS1Df1f0O2g03::S1Ef1O1g03;OS1Ff4!s2$<ef3O1g008WS1Gg0092S1Hg009NS1Ig03>0S1Jf4O1O2g009lS1KQ!s7%g00:HS1Lg007;S1M!uK/NQ1MQ!uB%OO2S1PO2O2Q1GQ!t&$CNS1Qp,2ds!tR$?OS1Rf5O1O2Q1HQ!s2%g00;iS1SQ1NQ!sS+O2S1T!sq,Q!tp$@kS1Uf6!se+!s2$Q1R!s9%!u,$Dhg005oS1VQ!tv&!s%+1!wa71!s/11!uN+WO1S1XO1!s$/S1YO1S1Z!s<3[!t:71Q!sO5\!tc:1Q1Y!sR1O1S1]!sT7!yV$^!sM/_p,3memp,1Sp,2spp,1pp,2zp!vi$p,3HFWO<!vf'_!sJ$O2S1`Q1H!s3$Q1LQ!x6&1!s%1!v&&aO1S1bO1S1cO1S1dO1S1eO2S1fO2S1g!w?$EoQ1VQ1[Q1\Q1]Q!tdRIp,1SO2S1h!yN%@:S1ip,1Sg00G5S1jO2Q1f!xR&H=!t9\K!y_$0ICS1kp,1p!z#%l!tR$iQ!s:'Q1T!t>&S1m!tA$JK!uT`g00KRS1n!tA,o!tA'n!tA3!t>$LX!t>cM_S1p!t>,q!t>'!s:&Q!|~$g00NeS1r!}'-sO2S1t!tX,PB!tXcQKS1u!tX,v!tX'!s:&g00RQS1w!uu/SY!tCcT`S1x!sI$!tD%y!xj$iQ!s;+g00UeS1zg004NS1{g00W7S1|g00XPS1}!v1'1S1~O2S20!tn/Yh!#4X+Q!v]+!s,$g00[?!u4WS21O4!u9'!~V/;!tT$22O1S23O1S24!#5}/25!sX$!t],!#3:1!s%$23!#38,26O1S27O1S28O2S29!uJ$\F!uJ<Q!ti23!sH/O2S2:!s@$r!tQ1!t0%;O1S2<O2S2=!t5$]]!t5C!x0&_3Q!wL/2>!se$`N!ttIIg00ad!sh1?O2Q1KQ2?Q1PO2S2@!sx$c@!t_FiQ2>Q!sg$20O2f@Q1FfEO1Q1Gg00<FS2A!#=O$<`S2BfFg00AlS2CQ15!v'$8O1S2Dg00BOS2EO3S2F!tJ$?6S2Gp,1SO1O3Q1GQ!sn$Q2BfFQ!sd&NQ!sW%HO2Q2Gg00dYS2I!#7^%!xY2WO1S2JO1S2K!xY'LO2S2MO1S2N!t0;M!#9Q&!wv$O!s^%P!tE&Q!tE$Q!#73$!t?-1!#:Y,!s8/4O1S2RO1S2SO1S2T!st%UO!#:w-2VO2S2!t{$X!tc>1Q2OO1S2YO1S2Z!t^&[!t^&Q!xF-\!uPA2!td&]O1S2^O1S2_!ss&`!ss&M!#;3,2aO1S2b!tfA!sq$cO1S2d!sq&e!sq&!u$$f!t_@!v=%gO1S2h!sd&i!sd&NO1S2j!sd=!vs%k!s\&l!u50!wI%:O1S2m!w/'nO1S2o!sv>KO1S2p!sv&q!xZ'!v},g01KbS2r!t,&!t$,sO2O1S2tO3!vC<J!sP%u!t+&v!t|,!w0&wO3O2!s$1g01B<S2xQ1>Q1>Q2xQ1B!s%$Gg01L@S2yQ1Vg01MCS2zp,2fxfI!tD$<!{s41!zf=2Q1!xT${O1S2|!uI'}!zc/!s$'S2~!u6%30fHg01OYS31O5Q!tL'1!tL4!#Av-!s8'!t&:32!t&&3f0Q31O5S34!ws%1Df0g03BES35fG!#Fo$GQ1EQ!s5&1!s5$Ff!s0&!wI+1!wI-XO1S36!t0&7!wD&tO1S38O3S39!s_;2JO1S3:!s_&;!s_&!#8='1S3<O3S3=!sf<]O1S3>!sf&?O2Q2\O3S3@!sW<RO1S3A!sW&BO2S3CQ2GQ2IQ1RfGO1!#;6-!#6$$6Q15O1S3DQ2Ag0000S3Eg01UjS3Ff0g01W1S3GQ3DQ3?Q!s/&B!s/';!s/'7!s/&!tX,{O1S3H!tX$!sB31bO1S3I!sB$g00f^S3JQ3DO1S3KO3!s$,S3L!{-$WQS3MO3S3N!uk,3f1O2S3OQ2BfKf1O2O3!#O7$i201rpB1120!{y3i212m'pB0121O2i221R!s3$2O2f0!t%,HQ2F!wq$!#9E7IQ!#97$N!s>5QO2Q!#7-3IQ!#6h$\!s>5`O2Q!#5v3IQ!#5X$f!s>5iO2Q!#5&3IQ!#4l$o!s>5qO2Q!#3^0IQ!#3C$!#365!sc0J!u[:J!u[:J!u[:J!u[:J!u[:J!u[:J!u[:J!u[7J!u[;Q!#5d6Q2yQ1V!#44'MQ30fLQ31O5Q!#3I-Q35fK!#3D0K!#3D4!~i%!~/%!}\/!}</K!}<63DQ!{C+!{:%O!{:/!{59!{/'!{&7L!x/:M!x/:M!x/:M!x/:M!x/:M!x/:M!x/:M!x/7M!x/<!sa/N!uA:N!uA:N!uA:N!uA:N!uA:N!uA:N!uA7N!uA9!zHGQQ30fP!zH9O!zH1O!zHYO!zHHS!zHaP!wm:Q!wm:Q!wm:Q!wm:Q!wm:Q!wm:Q!wm7Q!wm:!s_/R!u#:R!u#:R!u#:R!u#:R!u#:R!u#7R!u#7!ylGUQ30fT!yl9S!yl1S!ylYS!ylHW!ylaT!wS:U!wS:U!wS:U!wS:U!wS:U!wS7U!wS8!s]/V!te:V!te:V!te:V!te:V!te7V!te5!y8GYQ30fX!y89W!y81W!y8YW!y8H[!y8aX!w9:Y!w9:Y!w9:Y!w9:Y!w97Y!w96!s[/Z!tK:Z!tK:Z!tK:Z!tK7Z!tK3!x\G]Q30f\!x\9[!x\1[!x\Y[!x\H_!x\a\!vw:]!vw:]!vw:]!vw7]!vw4!sY/^!t1:^!t1:^!t17^!t11!x$GaQ30f`!x$9_!x$1_!x$Y_!x$Hc!x$a`!v]:a!v]:a!v]7a!v]2!sW/b!so:b!so7b!so/!wLGeQ30fd!wL9c!wL1c!wLYc!wLHg!wLad!vC:e!vC7e!vC0!sU/f!sU7f!sU,!vpGiQ30fh!vp9g!vp1g!vpYg!vpHk!vpah!v%7i!v%,g03Cb!#o/$!#o&'3HUBO4!sU${g016SS3Pp,1SQ2DO2S3QQ1I!s_$Do!s_91K!#xN'g03F<!sL>!#s;'!sQ$GL!tX>Q3P!sT+!tX&R!tX'H\!s_C!#u|'NO2S3S!s_'Ij!s_Cn!s_0T!s_'K8!uL:yfmQ1Efo!xv%!sn%1z!vh%aUS3Uf!ud$Q1T!{J,!sH+3LFS3V!sH'!y2+!sO6M^S3W!sO'r!sO2g03O6S3XQ1|Q1}!sL$1Q1~!sn-g03PDS3YfpO1Q3Y!t77Q!sB$!tS/!s?&r!s?%!tC,!zH,!|gGuQ30ft!|g9s!|g1s!|gYs!|gHw!|g\!wL&Q3Ufr!x:;Q3V!uD'!x5<Q3W!sJ'!x03Q!x'+s!x'5Q3Y!uZ$!w~;s!w~;s!w~<!u35t!u3Ft!u3Ct!u39t!u3>t!u3;t!u39!z1GyQ30fx!z19w!z11w!z1Yw!z1H{!z1eVfv!w_Fw!w_Cw!w_9w!w_>w!w_;w!w_:!te5x!teCx!te9x!te>x!te;x!te7!yDG}Q30f|!yD9{!yD1{!yDY{!yDGp+01@!yGeWfz!w<C{!w<9{!w<>{!w<;{!w<8!t?2|!t?9|!t?>|!t?;|!t?5!xSFp+01BQ30p+01A!xY8!wE$!x\0!s8'!x_U!s`&!xbID!xb[!v}+~!v}8!tS'!w$:!tr5!w',!sB+!w-2!t+2A!t+AA!t+>A!t+3!x2JF!x2&E!x2<D!x24D!x2\D!x2KH!}n^!vj%C!vjAD!vj>D!vj4!sc2E!sc>E!sc1!wMJJ!wM&I!wM<H!wM4H!wM\H!wMKL!#6=^!vI$G!vI>H!vI1!s9$Q1D!v-$!v'$!ug$g03Q\S3Z!$>@-p+01K!#J^0+01JO9!sV%RaS3[!sJ$!v5$g00:eS3\!s8$Q!$89'_O2S3]Q1_!w2%!sF&!$7<$j!s:0!$FE/!s?1n!s?;!#MF's!s?2!#N@&1w!s?$g03T5S3^g03U<S3!$@h&!u3$!xr%=g034PS3`!v[$A!sG%f0O1g0110S3aQ1@O1S3bO3O1S3cQ!sP++01M!y1$!sB%!$&7&31x!x:$3p,3ROM!vG&!xG3!#3IKO!zz&N!zz<M!zz4M!zz\M!zzKQ!zzX!y~5M!y~4L!y~$Q!yy%N!u4&\!uy&!yg3N!yg6N!yg;N!yg;N!yg;N!yg4Q3^Q!y]/!#~y%1=Q!y12P!y14!y+3N!y+8!uq+O!uq/O!uq5O!uq6O!uq;O!uq;O!uq;O!uqDO!uq;Q!uqDO!uq5!{uJS!{u&R!{u<Q!{u4Q!{u\Q!{uKU!{uY[!t3+!w='R!xW5R!xW6R!xW;R!xW;R!xW;R!xWDR!xW;T!xWDR!xW6!tH+S!ub5S!ub6S!ub;S!ub;S!ub;S!ubDS!ub;U!ubDS!ub3!{9JW!{9&V!{9<U!{94U!{9\U!{9KY!{9Y!w-$U!xH5V!xH6V!xH;V!xH;V!xH;V!xHDV!xH;X!xHDV!xH4!tF+W!uM6W!uM;W!uM;W!uM;W!uMDW!uM;Y!uMDW!uM1!zmJ[!zm&Z!zm<Y!zm4Y!zm\Y!zmK]!zm^Y!x36Z!x3;Z!x3;Z!x3;Z!x3DZ!x3;\!x3DZ!x31g03VO!#BC2[!#BC'+01Zg03W^S3dg03X9S3e!sTAO8!#Gm$YDS3fQ1V!sH'!sD&4!sD%ZOS3g!sD<[XS3h!sD<\aS3i!sD'!vI+!#nv%1SQ1}!u^'6g03]lS3j!sr,2zp!sG-4!u}'f=O3O9g01@ZS3k!t',!$[]22Q2gO!$R='lO2S3mg007YS3nQ!s%'g0088S3o!sK%pO1S3qO1S3rQ!#M`$ZO1O5g03_5!vi3\!vi/[Q3dQ!w55!sJ1!w5$Q!w0+\!s?,4!s?$g!s?;h!s?;!vy'\!vy<[O1O6Q!vt+\!vt/[!vt0>O3O9Q!vo+\!vo8!$rx'S3sO2S3tQ!vj-Q3rO1S3uO1S3vO1S3wO1S3xg03`DS3y!tA'5g03ac!vI3]!vI/\!vm9!sJ1!vm2]!s?,!vm1!s?4h!s?;!vm']!vm<\!vm1]!vm/\!vm0?!vm1]!$c=62c!vm,zO2S3{Q3r!#5s%\!vH&bo!u|3^!u|/]!vH9!sJ1!vH2^!s?,!vH1!s?4h!s?;!vH'^!vH<]!vH1^!vH/]!vH0@!vH1^Q2W!u}$U!sQ'5g03d9!uY3_!uY/^!u}9!sJ1!u}2_!s?,!u}1!s?4h!s?;!u}'_!u}<^!u}1_!u}/^!u}0A!u}1_!$i^79!yG,|O2S3}!vH$r!st'5g03eF!u|3`!u|/_!vH9!sJ1!vH2`!s?,!vH1!s?4h!s?;!vH'`!vH<_!vH1`!vH/_!vH0B!vH1`!#4X61b!vH,~O2S40Q3x!#=['!vG$fN!u{3a!u{/`!vG9!sJ1!vG2a!s?,!vG1!s?4h!s?;!vG'a!vG<`!vG1a!vG/`!vG0C!vG1a!vG42^!v@$4!s'$2O2S43!yg$Q!sr'5g01@>S44!#bZ+aO1Q1{!s|,cQ!zD$f0O5i241zpB0124f!#rU,fHO6!sV,bQ!zt+!#D$%5Q!t-&!tE$b!t-2dQ!tc$f0O5!t%&!#Dd,fJ!t%/cQ!u6+!t%'g03gXQ!#9s$!$8V/Q2Eg00e^S45p-0p-0!tP$!s%$3Gg00g>S46g01mOS47g01n;S48!$/r$onS49!sO$rO2S4:Q!s?$Q!s:&qO2S4;!s:1pO2S4<!s4'oO2S4=O3S4>O3O3g020WS4?O2Q3JQ46O1O3g00gjS4@!s5$g00hJS4A!tL$0iFS4BQ1{O1f1Q!s;'hhS4CQ1{f!x3$Df3Q!s5%3O2S4EO4O4g00idS4F!s`$g00jBS4Gg00jfS4H!s;'kQS4Ig00l0S4JQ4Jg00lPS4Kg00m0S4LQ!sQ&Q4IQ!sG$Q!sB%TS4M!sB:n8S4N!ts%ncS4OQ1{Q24O2S4Pg00oFS4Qg00omS4R!wE$aO2S4SO4g010PS4TO7S4Ug021CS4V!t27f5O6S4WO7Q3aQ4JO1Q4G!sN7Q!u59Q!u09Q!u'$Q4SQ4QQ!ti&!u+$XO4Q4TO7Q!t\:6O6S4Y!t\xg011RS4Z!tg$Xg01?[S4[!s4$!vu$1NO2S4\!%=O&cO1S4]O1O3S4^O3!u?-!y+$_!u?+!uw@_g0125S4`Q4^!sX&S4a!uV/!u?W3hk!t+$^O2!tf$!t[,aO7O8O8O8g012\!sj,KO2S4bg013>f0f2g0140S4cQ3Eg014JS4dO2S4eQ2A!s9&jf0f2O2Q4dO3dg015V!ur$If1O3O4S4fi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#P~$9i2:4__x3!s4$:i2;4__p!sP%;i2<4__p!sP%<!#3r21GQ1HQ24f2O2f!#v/%1Hf3!s6$5!s6'Q2If3!%:y+4]O1S4gO2S4hO2!u\$1Kf2Q4hO!#Wg%1Hg03iNQ4hO1!s}%Kf3!sF$S4iO2!#P}'!s+/128!s+$9!s+$:!s+$;!s+$<f0Q1H!#Eo%e!#R{$2Q29!#6L,!sB,!#6j$eO1p+0!#7=$_!#9,$8i2=7__arith!vq$=i2>;liafast_de!w=%>Q2EQ45Q1{!#5d&Q!#5]%!#5%%1O2S4jQ!#4x%!~KpP!zJ0S4k!|&C!sV$!#5%$8O2S4l!sa+mO7S4n!|3_!~3'IO2S4oQ4`!th/p!thE`Q!~z&!~o%9O!{^$!sf$O7O8Q4bQ4!{b&!{V%!{M%!{E%!zY00O2S4qQ1Hf0!u^&rO2S4s!sH$K!|a%2S4tQ1Kf1!%B_,9!#We&!yy/f0!yL,!y8$O2!x{%!xl%!#A<$2!#:u$1XlS4u!sr$;O1S4vQ2IQ3P!#=e-!t;$4vO2S4wO2S4x!#\@/2!sW$!#>;4O2!#|?'4uQ4vQ4xO2!sO,!$$H0!sH%!tH/dO1Q!t=%y!t=;d!t=Ay!t=+d!$$zMi!#`,%h!#`,;g!#`,3!$OHX!s`&!#`,H!$ON\!v{7f!v{&!vx;f!vx@!sm+g!sm&!w/+g!#B6$3ikS4z!s:&h!sK$!#3x%!#3u3!#BD$!#3p+!}$@o!}$1<O3S4{!#:t'!|z9!$PW%!ya%|f0!#5l&?7!#5l%!s7$?S4}!xW&HQ1!vH-h!zE+~O2Q1KQ4~!ui&g03jRS5!yC$ig03l2S51!xH$J!s9$!xH42Q1Cg03mCS5!wb$!xr'j!sP2!sN&n`S53!sN%!tY%k!sN840@S54Q3rQ4uQ1O!tO,l!sU1S55O2S56Q51Q55O1S57g0165S58Q1{Q3PQ55!%@v$59Q1{!x_&3P!s}3m!s}3:O2!#4>&SQ2Dg01A\S5;!#]?$5<O2O2S5=O2Q3Pf0Q5=!{,%0124Q!tI%!t>-f0!w@$PQ5:!tZ&>!s-$!sX=Q5>f0!sE+4c!sE%!t<$!sM$PO2g041S!uT%!zDIg034iS5?!#9EU!#8\-:O1O3S5@g01?4S5AQ4o!#8j&6!zl<!uK%1P!$VG&5MS5B!~T%!zz'!zo%O3O6!u[$6!u['24Q1OQ55!|yn!#;d$OO2!|sI1OO2!tt657g043@!z5$O6!$Y5$4@!$26$5Cg01SYS5DQ3rQ56O2Q!s1&7O2O3Q54Q3x!#4j/mO!#4j4S5E!|6,!z`4FQ!{J,F!~+%5G!z22!sd+n!sd1!~K%!yv2G!yv&E!sD$g044U!tJ7Q4wO3!ug'5C!uO$xQ5E!uZ&xQ5FO2O3g045=p+01o!tN$!~w,!tY2S5H!t1$!~;%5Q1Dg01RWS5I!sc$Q2GQ3{O1S5J!va'H!va%2!s~%!s5$2g046Y!sW&!t7'o!t73K!uB%3Q1E!se&oQ5KO2O1g0487Q!tA$21Q!t9+!sq'20!sq3LO2O3S5M!sn%20Q5LO2S5NQ!#6',!s\3O1S5Of1f0!u\$Q5IQ5M!uU$mO1S5P!uU'O!uU%0Q5N!s3%2g049V!t8&1!tc,1!#682S5Q!tN01!tN5Rf1!uv&0Q5QQ5R!ut&;7!t^$!uw$3!uw62!uw3S!tt%!u++!tE-2!tE5T!vM%U!tE$!u>$2Q5SO2Q5TO2S5V!zg+!t75W!vP1U!vP$tO1S5X!z-'W!tZ%3Q5V!s3%2g04<V!t;,3!u?,3!#9e3!u1/!sD3!tP$Y!tl,!sF2S5Z!vn+3Q5YQ5ZO2O1!|_$Cf8O2!}B$C!sC$!tZ'4!tZ,4!tZ@4!tZ5!tW,!sa4f8O3Q44!t<35!t<,5!u23[!t?25!w~5\!tB/!sg4]O2Q1C!w`'!yU'7!yU66!sa3^!yU=6!tU5_!sT%!x_'!t`+!s}4`O2O3f0O2i2@1dpB012@f2f9f0O6!tv36!tv,5[!t]2\!t?15]!s~$9O2!w%66Q5^O2Q5_O2Q5`!v1&Ef0O1!tN+:f1O6Q1Ef:!|{$>7!v8,7!u93a!#n}$27O1!{-$>YS5bQ1KQ!s@1Q1H!s5,Q5aO2g01XOS5c!sO2O3Q5c!t>,8!t>1!sP&8!s2$3EQ!t9%!sT+9!tl3d!sW&9!tR19O1Q5d!$+[J2?!#KT$2>!#KT+S5e!#KW+EQ1Cf3g04?=S5ffA!t_,=!t_3gO2fAn010!s#$20000S5h!#L8'5hO!#L1O5g!#Ks;2A!#Ks>S5iO!#Kv81!vp0:!u73j!va&:!x^&@X!zd0<!|\6;!sj3kO2S5l!|_;;!#3O4!|\8!sN32O3S5mf?Q5kf5f4!#7&+mQ2XQ!t>%f!sE$!#6q%B2f@!tt,<!tt3nf5!#6&%ff@Q5n!#9q$1[9S5og01[ZS5pg01\bS5q!#k]$2>g01]hS5r!yL$g01^lS5sQ1{Q3GQ1{p,1S!s0%Q2M!s/&!$0n'!s5&n!s51p!s51u!s51!%j5&!s6'!u5'!s6'r!s62I!s/'!z[+!s6&J!s61!#Cm&!s9$!#C1$t!sQ'U!sQ+JQ1{O1!%SL-!s$3g01_IS5u!s0$`PS5vQ3!sf,W!s0+V!s0'1|!#r=$2=O1O1O4g01boS5wO4S5xO3S5yg01jMS5zg01g5S5{!$&u0!s%_xO1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EQ3l!{o$!uGF!sX%FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO4S6RQ3GQ5pQ5zQ6EQ3z!tH&!sM%SO4S6T!sH1sQ3x!tj&!sm%UO1S6VO4S6W!sP%g01d3S6XQ3Mg01l]S6Yg02[\S6Zg01iES6[Q1IO1!t6$!tl$\O2S6]Q6Zg02]lS6^Q4vg02_4S6_Q6VQ!sG%`O2Q!sA$Q6VO2O2S6aO4S6b!tn02V!vZ,!ti%cO1S6dO4S6e!sP&!ti&4CNS6fg02\dS6g!s~$^Q1OQ6_Q6S!tB$O2S6hO2S6iQ!sh%j!v&1|!vL'!v}$kO4S6l!sH1~!vL&!w[%mO4S6n!tT11e;g01emS6og01h=Q6kQ!%e:&2Q6mO2S6pQ!sa%q!u72D@g04E2Q6ZQ!vr'6mO!s6%p!s9$!%f''6rO2S6sO2S6t!sS'O4S6u!sy/Q6YQ6g!s\'!tK&v!sU/w!uU042Q3rQ6\O4S6xQ3JQ5pO1O3S6yO3S6zO3S6{O3S6|O3S6}O3S6~O3S70O3S71O3S72O3S73O3S74g01<dS75!#6>&Q3mQ!$9H&!~o%!s0'fR!#PN%!sB-!#V|&!s9%>O1!#W',!#jz<j!#T'I_Q5A!#qf-!#gl>S76!t]+f0!tU%1!s>$7f0!tn&?O1O1!#TE,>Q3P!uD-5=O2g0173S78!s=0!uAI!#m3mo!#m3079!#kIF5@!sV+:O7S7;!#m$'7;!#kJBS7<Q!#kM'1If0O2S7=Q1Kf0!#\o$7>!#AX%H!#kJ&7?!#kJ%P!}g$7@!#k@-S7A!w</p+02:!#kC13O6O8Q2xQ5CQ5C!#B5&?Q5CO1S7Bg01BVS7C!zV&?Q2GQ1ig021gS7DQ!#=w$@Q!#=r~!#=r`>!#=r1>!#=r4>!#=r&7EQ!#=r->!#=rHQ5uO3Q!#=h'>!#=h'>!#=h'>!#=h->!#=h$Q5wO4S7FQ6EO2S7GQ3lO2O1Q3rO4g01CVQ5C!xo%H!#ig&g01D8S7If0O1Q7DQ7FQ6QO2O3O2i2A2bs!y\$AO2eQ!#Bh+Q5xQ6RO4eQ5oQ5pQ5yQ6TQ73Q!#3s-!$?++!#3W$!s0'fP!#3s&!sB,!#3s'!v~'!#3s376Q!~M%!sH$!~M9!sv+5=O2Q78!s80!~H,!yl%46Q47!$0-&:Q4>O3Q!$/d$!sB0g02F=S7J!s1&f!sg$NO2S7KQ4;O3S7L!$0s0nQ3oO!|T$MQ4=O3S7NO3S7OQ!$0i0O3!#3p+!#n7$!$0\0!s6+2Q4DO4S7PO4S7Q!#4BZU!$,wG!#yo'7R!$//~!#5U,S!#{bEg01>QS7T!s7$\Q4SO3S7U!si+V!ty-7;O8!#5gB!s+$9S7W!xz&!#z?'!w{$XQ1Hf1!#z?$7Y!#5p&f2!sD%Z!sD%1SQ1Nf2O2S7[O2S7\O2S7]!#6C+!s@$^!$&+$!#6C$!$%[:S7_!#zi-!{E,p+020p+029O4!#6[D7BQ!#6N2Q7GQ3z!~]+Q!~Q,Q!~L1S!~L%!~F<T!~F1WQ72!~F0tQ3x!#L@,5tfQ!#gl%!#LX/!#pO,Q5;!#J0$7`!#9W$aO2O2!uLMs!uL%x!uL?V!uLBW!uL1bQ71Q58Q3EQ4dQ3E!sz&3E!#j]$!#CF&1I!#V]17b!sJ%Q5c!#y{+7E!#SB0S7!sC'7EO2S7dO2S7e!s{<O3i2B1b!u1$B!tc6!s^'7b!#5z%BS7f!#oygO!t,-O2S7gQ5AQ7g!#p%B!te1!sf'3S7h!#p90Q7heS7i!vJ05t!vJ3j!sC&5tO2S7kO2S7lg04F:S7mQ2AQ3EQ7lQ4dO3Q1KQ7cQ7d!|n'!s7$jQ7k!#eD$3EQ7e!sP$!sE%g04FUS7n!sJ,EQ45!$5_0!#8j2g01ndS7o!$BR%MS7pQ1{Q2r!vC+qQ4;O3!#8S&<Q!#8>$r!#9E'!#8@&!#8>2D!#89+!s+%CQ1{f4O2S7sf4!x$'O4S7tf4Q!$Au$!#8MC!xM@!$<e$2!u0+uQ5AQ4S!xM'!#8>B!#IGE!$>S$S!t9&2OO2S7v!$2O'!#9HwPQ4QQ7v!zb+!$A'/!#H%D7u!#zP&8!#91J!s+$:i2C4__x4!s4$C!s+$;S7w!yd3!#K|$1f!$,8'f1Q2If3f4O2!$&m'24f5O2f6O!$;h$f4!$;bMC!$;h$S7xf0!$;S0!#6z$?O1!$-S1!s9%wO2S7yO2!#4e,!$3M1fGfHp+020O8!#9x/4O6!~Q2!#5Y$7l!#5~=zO3eQ5cQ1I!#a?/7{Q!~4,{!}b$S7|!#|[&!sO/}!u|%S7~Q7}Q7|!s5&80Q7n!sS381!~90!#OAlk!$H>:3O6S82O7S83!z<,p!yfH;S84!yL'GQ4qf!u8$5Q4t!xf4;S86!xT2!wg%3!wg:!w_&{!w_=87Q7zO3S88eQ88e!#<:&DQ5xQ6]O2!s1'aO2!x0$!#<40b!#<40eQ70!#>Z-!$_%,!#>B$!s0'fO!#Iz&!sB,!#Iz'!#La&!#Iz<Up!#Iz;!sv+!#Iz'!s8-!y++!$So1!#J'/7J!s+$KQ4:O3Q!#7oE!s+/Ef3!#7`+!s20!#8F,!s=-O4S89!zL[W!#8>G8O2S8:!#IV/O7S8;!#74Y!#WXFQQ!$QW'S8<!#8G\Y!t9BXQ4QQ!#J7'8:O3S8=!tG+>O7S8?!#J:1!#81N!}U%!s+$!$MH5f3Q1Hf2Q28O2O2S8@Q1GQ7?Q1Hf1f!s8$AO2Q1Gf6Q1Hf3!#JS%4!sS%BO2S8C!#JP+3O2S8D!$M6$!#JP7!$M3J!#Jh4O2Q25!s?7!|V,p!#K3&8p+029!#8>1!#K8N2V!#K8Ed!#HjAe!#3\0jQ6~Q4z!$<U%5gO2S8EQ4wQ!$?w3!s=$O2S8F!$?p$8F!$B[&!#3t$!#t>'>O!#t>08!#ZA$K!$<p$!sj%H!#3n,!tz%!$<K&!sT'!#49/2!#4Y/!#3c+!#9r2!#D',EO4S8I!#CZ`!#BP$_Q7uO3S8JQ4`!~V'!&T-%2S8K!{y+L!{t+8L!{pO!{^-KQ2If0f1!$UH'Q2I!{W'Mf3!$M}0!zk/!vL+!%S'/!wW&@O1f5!#RH0!x?$G!$:g$78!s1%!v|4!#Zf1!$cw'<!#7s&M!#7v,=!#_E'!#7wF!#Yv+E!#7e$!#7Z&!#g>v7u!$\o1!#6aD!#5N'7u!$SY,S8N!#H5w!y~'!$`R1WO2S8O!u+H8OQ!$`M-!$`J`!#jg%8J!tII!{~%!$Lw&!#Ic$!{dMS8PQ!#8G,!#80$0O2!$W2$!#7~$!$%[$!$^g,1Q4h!$_3%4i!#k$,Q2If!s=$S8Q!#4T%Q!#4T%!#8;@S8Rf0!#I8%!|Q:p+02:p+02<O5!#7i2!#6=%8GO2g04G5S8SQ8G!#Ra2!|_57NO3S8T!#R'F!#Qh'8U!|2[!#H+84O6S8V!|PHl!yu6!tQ9!|7/!$^V[!&`V%!s%L2;O1!s$?S8WO1S8X!$h_$!{EQ!#Z\&!si%Y!$KY'!{UR;S8Z!#@y,Gf2Q7YO2S8[Q!#cj'8XQ!z|-!t:$!z|A;S8\f0!#?o6!zu&!#sO%!zu12O6i2D1H!s5$D!#=h%!#IG'O2eQ1K!#Kg&i!#Kr+dO2!#?<5j!#?<0lQ6}!#cN/!$x]0!$y-,K!#Kr&!sB,!#Kr'!sK+!#Kr'S8]!#Ku2!$yY'!#Ku/S8^Q3P!s|-5=O2S8_Q78!s;0!#zA~!#zA67g!#kj08`!#IgG!{u%<!z4+S8a!#k_1!#zFA8bQ!#6]&!#Qe&f0O2S8c!$fr%<O2S8dO2Q!#z/18e!w'/!$Nl$!#z/E!#h+:|!#F@Ek!#F@Al!z&1nQ6|!z&/!%+50!s/+fM!z$'!s@+!z#+!sI'!y~-f!y~3!%,,&!y}2gQ!&16-7aO2S8h!y|$!s:,!#Rx5!#Ru2L!#uz-!#Aq?7Pf2!#RX0!#8h+i!zq~!#bS$JO2S8j!#67&8VO7S8k!#AJZ!#Si@g01=nS8l!{m&!#Q@+j!#E<$Q!$^,0dO1O3S8m!#C3,n!#eL`\!}a2o!#:qB!$,FH!#A`'S8p!#dHS!#S7%S8q!#S:0!~70!#J]%S8rQ1Gf!&~P%f1Q7[O!'+C&S8s!s=$!#vg$8tQ1GQ!#S%&!#Af7!#9n7!#R{$S8uf0Q1qQ2=!#7m-!{f&!$\H&23p,3HD2O7!#3D\~!#tJEm!#3DAn!#3D0qQ6{!#C-7g04HAS8vQ4=!#C9,=Q4<!}^&!}`8!#B{\!}9E!#jl'!}-$!#kNLQQ!|S%!|P%7u!|F13!$%g&_!#LW+!#@^O!#k\,8r!#}Y%iQ1Sf2!$xv,!#S3%xO2!#IC$!#@X<yf0!y_>!#Q|11H!#?}&m!#@0+p!#@07q!xf1uQ6z!#xM/!%S}%{g04HmS8zQ!#yt-!uG$!tb/NO2!#8a+2S8!#x$-8|!#g8=}O2Q1I!%T~$012BS8~!tU&3M!tU/Q8z!#z&-!s[290!#z1I!$m\V!#z8$!$mDM!uc+O3Q!$mD8!uM8!%yy$!uM$eS91Q8|!#nm+8|Q3MO3S92!#5/,Q8{O2S9!#yg%S94Q93Q9!yb&S95g04IKQ!wR096!#NCA!#Wg+<O3Q7N!#<s3S97!~<e8`!}j2!#:-[!~c,!~^H!#3@$!~^/4_Q4\O3!#]j$98!~Q+!~SP99!#9r/8cf2O2Q8t!ws/!~c+N!#TX$!#L3C9:!~Y&!#C#'!#EM/!#95%!#L304O6!yr8!|v-S9;!#us'!}h,9<!z',9<!#ur$9=!#ur&!sN->!t~%Q9>Q9=!s2&!#uk%!sL+!#Jd^!#?=-p!%1&GHQ1Nf0O2S9?!#tv1!#E~,!vL&2S9@!vO1S9A!vR2!#5<$9<!#4d<9B!vo1Ce!sg09B!#6$<8x!#6$09D!}T,!t?<!t9-E!t9-!#8-%t!#89+!$Nh%2S9FO3O1!#8C3u!#8C0wQ6yp+01@!sw1vO2Q9F!#w$5w!se1!$OZ'!#K5/!%Jm0!s0,fJ!#K7&Q!#R94Q!#R949G!#K92Q!#R989HQ3P!s|-5=O2S9IQ78!s;0!#R9_n!#PkN9JQ1{Q4s!#PJ29Kf0!#|;2!#PJ\42!#PJE\!#D+AxO4eg023LS9L!xE%O2O6!s$9g023mS9M!sg/!$V<%RQ74O3O4S9NeQ9Ng0254S9O!sx$!t?'?Q7FO3!sX'!sa+!$VQ&!$W1+!$X5'!$Xy'!$YL&!$Yw'!$Zj+!$[E&!$\l&Q!$]G'6R!z]'!$Kq+S9P!$L&0S9Qf0O4Q!uL+?Q7FQ9QO4S9ReQ9Rg026BS9S!v|$=!$jo&Q2FO2S9T!'6n9!sJ&HO2S9UQ2NO3S9V!sG6QO2S9WQ2XO3S9X!sG6[O2S9Y!'</$9Z!sG6`O2S9[Q2bO3S9\!sG6eO2S9]Q2fO3S9^!sG6iO2S9_Q2jO3S9`!sG6lO2S9aQ2oO3S9b!sG6qO2S9cQ2tO3S9d!sG6vO2S9eQ2wO3S9fQ45O2S9gO2S9hO2S9!tP$jO2S9kO2S9!t>$mO2S9nO2p+01hQ9SQ9VQ9np+01d!s4$XQ9mp+01`!s4$ZQ9lp+01\!s4$\Q9kp+01X!s4$^Q9jp+01T!s4$`Q9ip+01P!s4$bQ9hp+01L!s4$dQ9gp+01H!s4$fQ45p+01GQ2EO4!s$5!u^,!xu$Q!$Uc'A!$Uc~!$Uca?O!$Uc0!s6,7yQ!$UQ-!s?$!$UQS!s\$W!s0+V!s0'!$UQ'?O!$UQ,9oQ6EO2!|K19U!vk&9oQ5{Q6FO1S9p!sL4W!sL,6oQ6EQ6[Q2V!#;A$q!sT4Y!sT-\!sD4[!sD-[Q2aO1S9r!sL4]!sL01OO1S9s!sL4_!sL1NO1S9t!sL4a!t@1nO1S9u!sL4c!uZ1\!sR$!$#%$9v!sT4e!sT-!u4'45O2!s$5S9weQ9weg026]S9xQ9o!zv%3Gg027eS9y!$V?$8ES9zO2S9{g029MS9|Q1{Q9zQ2DQ6EO4Q3GQ9{Q!s=+1NQ9p!s=52PQ9q!s=6ZQ6\!s=6_Q9r!s=6dQ9s!s=6hQ9t!s=6kQ9u!s=6pQ9v!s=6uQ6!tA$JQ9!{W:S9}O3S9~eQ9~Q9SQ1GQ1hQ!&HO&M!#qNP!s%V8WO1S:0O1!s$_S:!s'$2O2S:3O2S:4!u>$!#xz'MO2S:5Q1KQ2MQ!sM%6O2S:7!sM0!'jX,:8Q!&K6-!sY%9O2S::!sY'oQ!&K?-!sH%;O2S:<!sH'qQ!&KH-!sH%=O2S:>!sH'vQ!&KQ-!sH%?O2S:@!sH'!'f]$!#5r'!sI%AO2S:B!u21!$0U,:C!s[$!#Ec+!'W]$6!vH%DO2S:EO2S:F!sh1r!sh-!%Tz$r!sh27!sh%HO2S:IO2S:J!sh1!s:$K!#Mq&!#TI':LO2S:M!sR1!#td&O2S:N!sY$!s8'Q!t/%OO2S:P!s[1J!s[-Q!s[$!s8'Q1MQ:0O1S:RO2S:SO2S:T!sc0!$HF'@O!$HF%:UO2S:VQ1KQ:U!{R&:!yf&WO2S:XO2S:Y!tQ1U!tQ-Z!tQ$U!u-1[O2S:\!#>J$:]O2S:^O2S:_O2S:`O2S:aO2S:bO2S:cO2S:dO2S:eO2S:fO2S:gO2S:hO2!}B$hQ:3!$Gjx79Q82O7S:i!#Iv+9!$GOI:j!$GO+7=f!v%$kQ7?!#UF3;S:l!$;W%i!#3V7!']X&!'d}$!~01m!#i9%S:np,1Sp+029O3S:o!#Jv-!v;y82!#~hA!#ni&!#wU$:mO2O3S:pQ4QQ!#nV'S:qO7S:r!#f=L!$#c&!~C%s!sn+t!w^Ku!w^+f1!#lz%0Q!vg-vO2S:w!$s\$!t3%x!wz7yf0Q1h!w;0z!#O3/4Q9SQ:7Q:h!s/$5Q:6!wOy!$+iE1_!%mL282!#jRK!$xU$Z!x<02!%J#$:{!#jBN;S:|!{{,1HQ1_f0!#iy$!#9z&If1!t&$S:}!#j45;S:~f0Q1g!'vG$+02:!$P]0!{P~!{P>!#ml%!#vj+!vwI:{Q4`Q!{%+!vaJ;0!z~1f0!#tr%Q1KQ:}!zq$!vW6;1f0Q1`!vW;!zl&:Q:g!s/$8Q:9!zlzp!z:1!#6OK;2!yR-K!$~]%!yR$!#6S7;3f0Q1m!#@,'p+028!yD:!#f<+!#iT,!$S85D!$#R/!$#^9!}|xP!yx$:!#uH8!$#Mn!#7]+8=!$#=$!{>7:t!#}=W;4!#}=27Xf2O2S;5Q8s!$t2$!z~,S;6!#j;:!s+$<S;7f0Q1l!%vV1!x_-3!xd%6!{Q6<Q:fQ9SQ1oQ:;!#i$i!{2ES;8!y}$?!zs2S;9f0!#GO'p,3PV2!#aS0S;:!znA!$|_^8VO7S;;!yi~!yi$7U!yiu<Q!xt%o!xt2n!xt27!xt8>Q:e!xt$qQ:!#gI&;8Q;9Q!#m?0S;=!wDA!$33D!$27D!$0p,!v+[>!tn08rQ!|RE?!$-+@2!%UC$!v\8@Q:d!v\$vQ:?!v\&:jQ!#FN+!&TY,!&LB-{O1S;@!#FB%;A!#BY&;B!&<p++025!#=r~!#=rJ!#FD1;AO2!{&A!#:jHC!#E[6!v$+O2Q!#EK7;Df0Q1v!vD?!w`&BQ:c!w`$yQ:Ap+01A!z}61!$M]7:!$Mf,rO3S;EO!$g|N!s+%E!$xd-!s2<!$<y1t!sO3!sC%!$X'%4Q4D!#eR%!xYC!x?F!$Ui$9O2S;F!s4'^O2S;G!$V2/bO2S;H!$#J3!#=pmoQ4QQ;G!t1'!&:gG!swFF!u&b!$R;87O6S;I!|@J;HO3Q4`!#8<=!$iYUC!#5F0J!{76!|]%2f3!#Jy&!#W=%f4O2S;Kf5O2Q;KQ1Gf!#]V$i!$zd$!#Gm+f4!#Gl0!s+5!#6I0!$z{/!#6U&Lf0Q1yQ2@Q2?Q2>Q20!#]8+!$=['0p!$P]&4O:!}}6FQ:b!s/$CQ:E!#5Wa!$x<,!#HBLM!t=&85!#H49N!$x253!#7_~!#7_-m!$=NN!#V7'D!$Vl+!u|JO!#7T-4r!y;%1!sp$!v27P!$V<1!v26!xN&JQ:a!s/$GQ:I!vFz`!#N-ZQ!#N-+8c!#N#=R!$?I1p+022!xq~!xq/!$Tg/!xqMH!$UQ+;S!v-KT!xt/8d!xt+H!xt9Uf0Q2:!v5@!xt&MQ:`!s/$KQ:Lg04Ik!#4u$g04JY!s1+KNO3Q1IO4Q4cg04L3g04LYO2O4S;V!se$PQ:_!s/$NQ:O!#>-5!#>$'7r!#=g:!#JcD!#JD[7SQ!&PB/79!#FaXW!uJ0;5Q1GQ7Zf4O2Q7^!#7N?!#7B'Xf!&H++2BO!&H+;2B!#J_,<!#G%0!#NKy8VQ!%KW^WQ!%JB/;S!w&W!#Jb0[!$RT$7\!{W%2!{W1!w->f!$}|7BO1O2S;Y!$e66!w5>!|9&TQ:^!s/$QQ:S!#K82!#oP&!x@$PO2!s5,p+02=!#4A~!#4A,7:!#4AWR!#:4SZ!#4>-!%]p$Kf1!sp$!#4>6[!wV&I!v5,!vAB!w:&YQ:]!s/$VQ:X!w:5!#s9'BO!#s9%;\!${P$;\fI!#8V~!#8V-p!w;XW!w;T]!w;/1K!%&`%!wB+W!wB9^!wB+;\!v78!w1&\Q45!s/$ZQ:[!#SW5U!{E+!|Z,!s<,p+02;!#ci<!~2,1!$d`6!%8L>!%7^D!%6b[4YQ!%65];IQ8>O7S;_!#5J1!#JwS!#5R%i2E4__p!$Dt$E!vW68@Q1Gf5Q!%5H&7Q8B!xm%3!#zz$;`!#JQK!#6#%!s+$Ef0Q;Y!#|//!xM%!#5~8!xd13!xi$p+02<O9!yn2!$9v8!$9~-!#M7&g029mS;a!$:$%B!$:$~!$:$a@!$:$1!s6,:UQ!$:$-@!$:$W@!$:$'@!$:$'@!$:$-@!#]Q$b!$:'&;cQ6DO2S;!#DE$Q;dQ:!%&C+!$%N&;aQ;cQ6FO2S;e!sO&e!sO>GO2S;f!sO&f!sO>!z6$g!sO&g!sO>IO2S;h!sO&h!sO>JO2S;i!sO&i!sO>KO2S;j!sO&j!sO>LO2S;k!sO&k!#NE$!sO8MO2S;l!sO&l!#H{$!sO8NO2S;m!sO&m!$/r+!sT9OO2S;n!sT&n!s}>PO2S;o!sO&o!#=0$!sO8UO2S;p!sO&p!#9D$!sO8cO2S;q!sO&q!tI'!$<M8!s$'S;reQ;reg02;1S;sQ;cQ3GQ9yg02<:S;tQ1{O2S;uQ9|Q!s4$Q6DQ:2O4S;vQ3GQ!s@0F!s@&w!s@4G!s@&x!s@4H!s@&y!s@4I!s@&z!s@4J!s@&{!s@4K!s@&|!s@4LQ:DO4S;}!s@4MQ:HO4S;~!s@4!$i}+4S<0!sE4O!s_%<1!s@4PQ:RO4S<2!s@4UQ:WO4S<3!s@4c!st&4Q3JQ;uO1S<5!#3S>S<6O2S<7eQ<7Q9SQ1!$$~'I!#3i+B!#3i'B!#3i'B!#3i-BO1O1S<8Q3of0O6S<9!yW%<9Q1MQ22O1S<:O!#]>$123S<;!t4$!t:O<8!%qz&!t0%<!t0&<!%%S$!t$+=!t$Xp!s{%!#Eo$Q<>!s{2?!s{Xq!s{%@!s{&@Q!uz1A!$8a$<BO2S<CO2!$E`$<YS<D!t',f0!$Wy%3!tN/g02>1S<E!sN1S<!%H-%<F!t90eQ<;eQ9SQ<=Q<C!t5%?CS<G!u0,!t5;1;RS<H!sN1S<I!t5&I!vE0eQ<=!t5%?Q<BQ1{Q<G!v0,!t09Q<H!sI1S<J!t'&J!t'3?!t'%A!#{D%<DQ<8!s|;E!sB&S<K!su&K!v13Ae!#?U,!xN2g02@[S<L!#?D%D!#?D~!#?DaBO!#?D0!s6,;\Q!#?D-!s?$!#?DS!{F=!#?5&<M!~T%3S<N!w2&N!w20!|J3<LQ<M!~'-3S<O!s_&O!xb0!s_:p!sZ%P!sZ&P!sZGq!sZ%!%;b%<Q!to1!#:|+S<ReQ<Reg02A`S<S!xo&C!xo~!xocA!xo2!s6,!#RL'A!#RL%!x~0A!x~IS<T!y%2A!y%+A!y%+A!#8\-AO1!#;3$U!y8$Q!#:B13oQ<:!s=6!y#%Q2<!sB6p!s=9q!sp%!#;%+S<VO2S<WeQ<WQ9Sg02BiS<X!$cx%CQ<MQ9|g02D1S<YQ3Eg02E7S<Z!&=:%!$Ee4!,'W1<[O3S<\Q3MO4S<]O4S<^Q1GQ!t13Q!t+$Q!t#%3zQ3lO3S<_Q4dO4S<`O4S<a!s^El!t_-1!'P~-<bO3S<c!su&!s'$e!suEs!su&4!sk&fO3S<g!sk&hO4S<i!skD2VQ!uz%j!s^&kO4S<l!#:i%mO2S<nO2S<o!$Kw%!};$43O2S<p!s4$!$In$<[!&ho%S<q!#Y_a!$Kw,!#ycE!$%Z142O2!%-{P;S<r!tz&:k!uV&1if1!sq%!#YH6<sf0Q!$Kz+;O3S<t!#XG7!uwZ!$JpI!uq2<[O2S<u!$#%%!%9P'<v!u}K!%1t&:w!xG%f1!xE/!$+B6<!$Jg0!v$$!$Jg2!#7`'1iQ7DQ<M!&;;$<!wr&!$Gd$iQ<{!t;/|O2eg02GOS<}Q<MQ<\O2eQ3Ep-0g02HTS<~!{+']O3S=0g02I1S=1!{P-g02J5S=2!sO03O4Q!sy%=3O2!$zI,101eQ<^!#?y$aQ<oQ!$^i%!u2$3{!tw%3m!#_Y%S=!uP'!~k%2S=5Q!'9C%2JRS=6!tX+5J!$u?$4dO3S=7!%#I`!#oF:9Q:qO7S=8!yQ,!$+?[!yn23zO2S=9O3S=!$CJ&S=;!zYP!v?%<O3S==!z\0!}ZES=>Q!#>>$7=Q:vO2S=?!yj/f1!to&@O2S=A!zx+!tA%B!%@P2!sx$Cf0!zq,2S=D!}s09SQ=5Q=7!wm&!wj4!%6U1!u~@=9Q4QQ=<!$00'!ua9Q=5!%5{0S=Eg02L2S=F!y^+!&C/$!#6Zk=;!~vJ=G!#5u+=A!~d6=HQ!#5V~!#5VA=:!%Z0+17O1S=IO2S=JO3S=K!z'1!ufJL!#5^1Q=@Q=I!#4J%!uv7MQ!#5L0!uv%g02MAS=Ng02MlS=O!#AG'3rO!%:i/!u#%Pg02NFS=Q!#AB%=OQ5;Q1Hg02NkS=R!se+!s]'!&=R$!$e[+=SQ3rQ=I!s?&!s|%TO<!{$a!%9+$=J!{$DP!{$'!%Bv%?S=UQ1=!#5|&{g02OMS=VQ1<f0O2S=W!#I2$=WQ1iQ3{Q5<O2S=X!#6\$Yf[f1g02P7S=Z!sj+Q!se%!ud$[O2S=\!sh$[Q=XO2S=]O2Q1GQ!s<+!s~%=I!#J%%=^g02P^S=_Q=\Q=]!sO31{f0!#Q2%=IO1S=`O2S=aO2g02QmS=bQ=\O1Q=Q!w>${Q1K!sY/!s4$!w?$bQ1K!%i/$O1i2F1y!sH$F!sN%S=c!u#$[!wm'!u>$dQ=XQ=ag02RKS=e!t/'!s%/i!t;0!s19i!sS&!t%$g02S1!s7%g02STQ1i!td&4O2i2G1m!s]$Gi2H1n!s1$HS=fQ3{Q3!sh&!#;=$5<Q=`g02T8S=g!z[&!s%%5;!za$!tZ8;t!',y&;f0O!%w]&3S=h!zd&=TO<S=iOBO<O6f0O4S=jQ=^g04M?S=kp,!+e]&=lQ1h!#8>%!s7%m!#=+&Q!}F-000S=ng00e6S=oQ1NQ1eO2S=pQ!$nl%NO2S=q!#9/&!#iy%1IQ1f!sl3r!sK'!sY$s!~&$0f:S=t!s}%f1O3pB0000i2I2Ha!uQ$IS=uQ!sS$!sd'!s~/!sF$vQ!tg&OO2S=wQ!t\,O!t\,P!t\3x!s|&!tL&O!tL,!tF'y!tF1P!tF3z!tF&4gO2S={!tF,4g!tF+4h!tF3|!tF04g!tF5}!tF0!sh0!sF$~Q=k!#Qh%LO!#}6%>!#z'&!s>+!#5c%!'@g%>1!sF'!#RK&N!sa+!$@f1S>3!uO'vO2S>4!uO-vO2Q4|!sT15!uG1v!uG4>6!sH&>!'|P-IS>7Q=k!%Eb,NO2S>8Q1qQ=s!t|'S!tj39!sZ$n!sZ0:Q1o!sZ-T!sZ3;!sZ$!#VL&!{S$><Q1vQ!{Y,R!sZ3=!}C&!#842!%V}x=:Q!%K@/!#92@uQ4`Q=K!$Gi4!#EsW_!tIT:p!tI+S>>!#},H!#55&!#E9$if0!#E6$>?!$H^$K!%Wz$>?!#9N'Q1GQ8A!$3e$1if1!$s4$2O2S>!%A:/!s+$9f0!#:c%@O2p,1Sf>O3S>A!#<%$i2J9__sat593!$&%$Ji2K!s9+!#<G$Ki2L!s9+!u=%Li2M!s9+!uJ%Mi2N!s9+!%_N$NS>Bi2O!s<+!&3D$Oi2P!s9+!#}V$Pi2Q!s9'4!#=l$Qi2R!s9+!%EZ$Ri2S!s9+!$`}$Si2T!s9+!u7%Ti2U!s9+!u7%Ui2V!s9+!u7%Vi2W3Hx!t:%WO2i2X2Hx!wW$X!#9/$O8!#~p2!#PD%!wd%C!#PW-3lO2S>D!$/D'GQ!#N[&Q!#NV,2GQ>CO1g02KRS>!'BT$l!&Z%%S>F!#Np%O2O2eQ!#Pg/Q<_O4!#QD%Q!#Q?+`O3S>G!sQ2!#Q5+!sE$H!#Q5'>H!#Q55a!#Q5$eQ<n!#Q50m!uU'!#Yc$b!'CT&2S>I!#AT&l!s>$S>J!ua55P!#Q9,>K!#Q9`!#Prg=!&>='>L!#X4P!uZ$M!#X41!#PVE>!#4n$!#PK,=BO2S>O!~F&1!vu/!}n/S>PQ!#P14>JQ>K!#P1g<Q4QQ>M!#H/B>J!#P11>QQ!#P+-m!#P+o>!&9mH;S>R!#P++>O!#5F3;S>S!#P+~!#P+C=Q=JO3S>T!#OqV>U!#Oq3B!#Oq?>V!#Oq2!#Ls/mQ!#Ld1m!#Ld$>W!~&%Xf[f1Q!#L_+m!#J=$>Y!#Kn%>WO2S>Z!#5&$!s<+!so%!#LU'>[Q=_Q>YQ>Z!sJ4`O2S>\O2Q=bQ>Y!#L;?!#Kn'=dQ>WQ>\Q!#K^^=f!z`$m!#Jw&m!#Jw&Q!#Iy/>]Q>[Q=lQ=nQ=pQ=rQ=uQ=vQ=wQ=xQ=yQ=zQ={Q=|Q=}Q=~Q>0Q>3Q>4Q>5Q>6Q>7Q>8Q>9Q>:Q>;Q><Q!#AU~!#AU6=!#@2S>T!#AU4!#@:]lO2S>^!#@:0^!#@:+!#?y6Q!#?e&!s+$J!s+$K!s+$L!s+$M!s+$NS>_!s/$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!#Ob%!#=_<>D!#=T-!#7,,!{M$J!#=Q8DO1Q!#=L$<b!&|-%S>`!#=L>c!#=L6dO3S>a!#=L;!sE$b!#=L+b!#=L5e!#=L$iQ<m!#=L0t!#=L0f!#=L,c!~A's!s>$S>d!#=L5X!%z~$!#=L$e!#=L~!#=LI!#fU2sO2S>fO3S>!&n:&S>h!#=eP!us$i!#=eUjQ!#=e1!#fu$!ta$kO2S>l!#=o+f!#=o9m!#=o6dQ>e!#=of>fQ4QQ>i!#=oCd!#=o2n!#=o/tQ3x!#=omh!#;BJo!#=o,l!#;26p!#=o~!#=oB>g!%<|&DO2S>qO3S>r!#=zWs!#=z2>k!s{$!#=z;t!#fm7Q=NQ!#fc-xO!#fc/!tu%uQ!#f^3Q!#fY5=S!xb$D!#;t%!sb%v!#fIh>q!zODu!#fI3>w!#@T,t!#@T2tQ7`O2S>x!#52$y!#@T1t!#@T%z!#@T&xO2S>{!#8,%z!#@0,t!ua$!sl%|Q=_Q>zQ>{!sJ3!#?@,2DO1S>}O2S>~!#@d%z!#@dLxQ>~!#@dctQ3!#cq&3tO2Q7`Q>}Q!#dXM=h!x[&>vO<!#AB,?0Q>|!#AB~!#AB~!}X&!#ABRr!#ABosO2S?1!#AB/?1!yy+!#AB_?!#X?$!#ABt!#Wh%!u1$3!#AM/f!#AM0d!#AM7?3!#AM+f!'0P%S?4!#AM>g!#AM6hO3S?5!#AM;!sE$6!#AM'?6!#AM5i!#AM$lQ!$aM$!uX+2WO2Q<q!u=%1H!$3H%2S?7!uH6X!#W_,?8!#A9~!#A9X2VO2S?9O3S?!$%S'?;Q<vO!+5KG!#@N3!sv%<O2S?=Q<x!#9w0!#@<5?7Q?8!#@<f?9Q4QQ<u!#8kB?7!#@<0!#@9-!&y=$!#@9k?!$$0I!#@6+?=!#=F4!#@3~!#@3B?:!#V|$?>!#@$U!#?}2?<!#Vy>!#Vv>2W!#=H12W!#Vv$??O2O2!#=E02W!#=E$?@!#<c%??O2S?!$gX$Q!s<+!sl%!#Vs'?BQ=_Q?@Q?A!sJ4`O2S?C!#=5$?@!#=5K??Q?C!#=5b2WQ2W!#A}&W!#Vs7Q?B!#<T~!#<T~!yy%!#<TR?>!#<Tn!#4`$D!#<T0D!#Vpg!s+$!#<Qz!u-%EO2Q<|!{B&7!#<A8E!#<A+[!&|#%!#<>>j!#<>6kO3!#<;;kO3S?F!#<;+F!#<;5l!$WC-O4g02T]S?G!sw/3GQ9y!sz%O2S?HQ<]Q3GQ?HQ<`!s/'d!s/'h!s/'kQ3JQ?HO1S?I!$OK,?JO4S?KeQ?Kg02UfS?Lp,2fxQ1Vg02W2S?MQ6!tB$!&K5%!s/GJQ3E!$Pk&S?N!s,%OQ3GQ1?Q9zO1g02XFS?PQ6Q!$Qk%!s>%Q?PQ6S!s95V!s95d!s95k!s95m!s95\!$R]%!s9%!$Rb2S?QQ9}Q<6Q?Jp+02!'[4%!$UQ~!$UQUCO!$UQ0!s6,!$&+'CO!$UQ5CO!$UQH?RQ5u!$UO+!s]$W!s0+V!s0'!$UO'C!$UO%?SQ5wQ2~!'~A%DQ31g02YKS?TQ6[Q32O1S?UQ3GQ9zQ5{!#SH%!s4+!'Ya%!s9'9p!sB-q!sP0r!s40u!s40v!s40w!s4+6E!s=,5|!s=,\!s/'h!s/'k!s/'!tO'6t!s/'s!sj,64!t7/65!u-,q!t%39r!s/'!sf'9!sx'9u!s/'v!s\'r!s|->!t20?!s40@!s40A!s40B!s40!xf&!{W$3!s$aS?V!&/k$`<S?Wg02aBS?X!'s^+6h!$ZM$?WQ!s=%!'ue$6`!s=3l!sT$!'sU'Q!'sU%!sM3z!s{,JQ?W!#3]+YO3S?ZQ3nQ6cO1S?[Q!$[k$!$s_'!$sN'!$s='!$s+'!$rs'!$rb'!$rQ'!$r@'!$r/'!$qq'!$q`'!$qO'!$q>'<!$^'6:W!$^'<!sB8p!s=9q!s=9r!s=9u!s=9v!s=9w!s=9x!s=85|!s=9}!s=9~!s=860!s=9!v2962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=%!$yJ@!s$cS?\Q3GQ<YQ<!s/+_!s/'c!s/'g!s/'jQ3JQ<Y!#5&+S?]O3Q3J!#AV%<Y!#Xd$^Q?]Q3GQ9y!s%'zQ1{O2S?_Q;tO2S?`Q9zO2S?aQ9|Q!s4$!s/$_Q;tQ9|!sV%!$gP$O4!#WO$!&=,&!sYD3~O4!#r=$6m!sYK|!t4+k!sYJ2V!sY+d!t4Ks!tg+V!sYKz!t4+S!sYKl!sY+QO!#7j$a!#BR4bO9S?cQ9QQ4c!%+l$bHS?dQ4@!&QS$2S?e!t-$!s9+Q!sU$O4S?f!'aR$?eg02cQS?gQ1VQ!#F4$4dQ?OQ?Qg02dRS?hQ2~!#Cc$g02e^S?iQ1{Q?RO2Q?JO5Q!&Ri&8Q?fO3dQ4eg02f>S?jQ16f0O1Q16!+>h&2AQ16f2O1f1f0!&VW'=V!+pq$!s/%1O2O3S?k!#M-$!sI,!%`@$!s/$0O!'\6&6f3O1!sA$!&hz&?lQ?k!sB&4O1!t$$!'d#'2f\f2!tJ%f0n20!#Jf&12!s-%0i2Y2b!#M8$Yi2Z2b!&lv$Z!s+$HS?mQ!uM4?lpB112Y!s+$Z!s+$HS?nf0Q1<Q30Q2GQ2~O1S?o!#So&~!+L4%!$Sw%Q30!uO$Q1<Q?oO2O3d!#mp%DS?pf4f3!u&&L!+D:+1Gg02g@S?q!$vq%F!$vq~!$vqaD!s?,J!s61!#HF'D!#HF6!sN$!$|qS!s\$W!s0+V!s0'!#HE'D!#HE$!$|}$?rg02hES?sQ?cO1S?t!zW$1!-ki$AQ3EQ!-lg$2iIS?ug02jQQ9}g02kYO2S?vQ?tO2O2!&pS$?w!xG$=Q2B!'v&%?x!&WT%!,r%5!x4%l\S?y!#Q`%EQ?rQ?cO4!+IW4!,tP%2!,tP%!-#K&0!&N[%!u>$m`S?z!u>&{O2O1g02nbS?|Q?!y;$Eg02oiS?}!sJ&~O3!st$!#TY$!#Up%2!+K:-1GQ!yy+G!yy~!yycE!yy2E!yy5E!yy7E!yyXE!yy+E!yy+E!yy/E!yy/@0Q!yl0!y;+!y2+!+36$@1O3S@2!y82Q!y3+FQ@0!y3:G!y3&F!x=$S@3!y64@0Q!y%%Q?|Q@!sS&!xo:!+Q%II!tC&H!tC&4!+uZ05ff!+Nc,!-vk1S@5O2S@6!#oM%EQ@6O!+PdO@5O1!+Pd:K!vm%7O!+u\R!{W2I!{W~!{WcG!{W2G!{W5G!{W7G!{WXG!{W+G!{W+G!{W/G!{W08!{W=!w\3!{H0HQ@8!{H/@4!{-58!{-/8!s\%!{-4!x50J!x5~!x5cH!x52H!x55H!x57H!x5XH!x5+H!x5+H!x5/H!x509Q?t!+ec$!x51!|w+L!#:r7!x>,IQ@9!#4`9!-'p%2I!#:m01!xU'9!xU/9!sP%!xU2!#4UIM!t8&!-zd$S@:!#4U3O!#4U+!-z+1S@;O2S@<!#4U+<!#4UQ;!#4U<O!#4U$=!#4US!{@+L!{@~!{@cJ!{@2J!{@5J!{@7J!{@XJ!{@+J!{@+J!{@/J!{@0>Q?tf3!{@52Bf6!w\%?Q!w_3!{@0!%F%&M!wH~!wHcK!wH2K!wH5K!wH7K!wHXK!wH+K!wH+K!wH/K!wH0@!#86/:!~_+4!~_'@!~_/@!w:%!~_3!x+57!x+%A!|q&P!s5%B!x8>M!x8&N!x8~!x8cL!x82L!x85!$r`'@C!x;0L!x;XL!x;+L!x;+L!x;/L!x;0D!#839N!#6y%M!#8305!xR'D!xR/D!sP%!xR0!#81IQ!t6&!/+M$S@E!#813S!#81+!/'m1S@FO2S@G!#81+G!#81QF!#81<!/+[X!{:29!{'%H!sz&R!#<cAP!{7&Q!{7~!{7cO!{72O!{75O!#4I6O!{4XO!{4+O!{4+O!{4/O!{40I!#4I/E!zu+8!zu'I!zu/I!w:%!zu1!wV/Q!wV&R!wV~!wVcP!wV2P!wV5P!wV7P!wVXP!wV+P!wV+P!wV/P!wV0J!#3d9R!~T&Q!#3d09!wm'J!wm/!uM$Q!wm/!#3bIU!t4&!/2C$S@K!#3b3W!#3b+!/1c1S@LO2S@M!#3b+M!#3bQL!#3b<!/2QX!zU+!%Yb&T!zU~!zUcR!zU2R!zU5R!#;>'N!zX0R!zXXR!zX+R!zX+R!zX/R!zX0O!#30/K!zA+<!zA&!w$%U!w$~!w$cS!w$2S!w$5S!w$+P!w$0S!w$XS!w$+S!w$+S!w$/S!w$0Q!}z/Qp!zn$!}z0!}e3V!}e&U!}e&R!w[+=Q2G!$/r$@S!,+>'!,+A%U!,+A+!,KL+!v?$TO!,'H22S@TO!,+F,!,K}0!sW7O!,+I1!vx'T!vx+U!sY23S@VQ2XQ!t8$!ua%S@W!$Z6+!z/%!uR2!z/+V!z/~!z/cT!z/2!s6,@!&&|0T!yuXT!yu+T!yu+T!yu/T!yu0XQ?U!yu+X!xx%?Z!yu>!-CI%2!-CI$S@Y!wI+>Q!ym5V!ym<U!ym7ZO3S@[!yp<!sZ2S@!+~G$@]!yv;U!#=I&!t80S@^O3S@_!yv$!ub,!#9>$ef0O1Q@WQ?mQ!#tr'3Q@S!$_j&2!#tj23!#tj'@S!#tj0@`!#FB&C!sP$2!,wL$BkS@a!s7%O2dO3S@bQ@SO3S@cQ58Q1=Q@S!s\$!wB3Y!wB&!/B'$S@d!wB+@f0!wA3X!wA<!/Ae1S@eO2S@fO2S@gO3S@h!wG<!s`4i!vn%j!wG;W!wG:kO3!wD$g!wD-012Bf1Q33f0O6!us5X!us&W!us&l!us+?Q33!ut3W!ut<V!z77mO3S@n!un<!sZ2S@o!#5+>V!uk:p!uk&m!|m,44Q5CQ@jQ5C!uh5Z!uh&Y!uh&q!uh+A!uh6Y!uh<X!u43r!t^%sO3S@tQ5Pf0!uA;X!#7G'u!uD3v!uD&s!uD+i2[1l!x6$[f0!,>2+@i!tD%wfZ!xF+!zy/!uB0!z;%@wO3S@xQ5XQ!yA6!vT'v!vT8!-I'%2!-I'$S@y!t8+B!vT6Z!vT<!-H]1S@zO2S@{O2S@|O!,@d9!-I942S@}!v{$!$'t$XQ!sc$!{Y-!vI'!,A&,!wv2O2S@~!vZ/!xv;!x:$!td6X!td6A!xa&@~!x54!--=%@{Q1{!v}5\!v}&[!v}%A1!t[+C!v}6[!v}+f0O2SA!,Mw;Z!tr73O!,DA6!sQ32SA4!u;%!t,$!vz-4f0Q@zQ8SQ@z!$cJ%8ZQ!+97:[!&Cu$Lp+02U!+974!wD'!yfL!yG$A5!uh%!xt&!uB3!yG32!u?&5!u?+g030lSA6!#NhF^!wb&]!sb$!#Ne3`!{C,\!{C2A7O2SA8!#Ne'A8O!#NeOA7O1SA9!#Nh:`f!t3$:!#NkNfCQA6!uc>]!uc&!/Pz%!w['DQ!/wY+A;!uw1_!uw,!/PS1SA<O2SA=!uw,=!uw+DO!$6x'=Q2BfDQ37O2Q38O3SA>!sA3;O2Q3<O3SA?!sA3!/vn'A@!sA3BO2SAA!vh$<!#RO32BfF!v_%B!vn&!/R;K!}F=!v%,!|^2SACO2SAD!zv%!}:'!|q+DO3SAEQ9S!wX&!~_3AE!#3M&!w?$QAEQ5ff^Q!s|%FO2SAG!w&'FO1SAH!w,&C!w,2C!w,/I!sA3!w,,J!sA3!w,,K!sA3!w,$L!w,$CO1SAM!w05E!w0%N!w0&^!s5%O!w39SAPO2SAQO2SARO2f0Q9SQAGQARfN!s1$HQAQfMQ9S!uX'APg04N0SAS!zz$fCQ3Lp+02Wf;Q4eO6g031FSAT!u&+!/{'$3:Q2EQ@a!s2%!#Dd$AUQ3DeSAVO2SAW!#Ln/\!#Ln~!#LnaZ!#Ln1!s6,!#?\'Z!#_P6Z!#L}WZ!#L}'Z!#L}'!{W$!#L}&Z!#L}-AXg031dSAYQ?VQ!vx%!,dl$3<f?QAVO1SA!%j8$=Q3<O2SA\!+p2%=QAW!zP&]Q!x-+!0$3&36!x--6!x-&^!x-%_O2SA`!x-0]!x-~!x-c[!x-2[!x-5[!x-7[!x-X[!x-+[!x-+[!x-/[!x-0aQ!x%&!vs$b!x%$2GQ9DO1SAcf@QA_O1SAd!x1&AcO2SAe!x1,`QAcO3SAf!x1,E!x1'>!x1->!x1&g!x1%hO2SAi!x10^!x1~!x1c\!x12\!x15\!x17\!x1X\!x1+\!x1+\!x1/\!x1-!x-'!vp$j!x-%\fAQAhO1SAk!w~&2\O2SAl!w~,i!#8@%m!w~,!0:Q&3A!w~-A!w~&n!w~%oO2SAp!w~0_!w~~!w~c]!w~2]!w~5]!w~7]!w~X]!w~+]!w~+]!w~/]!w~6!vp$q!}-'!#Mi1]!#?P2rO2O1SAsfBQAoO1SAt!}O's!#HA$!xL%pQAsO3Q!'~$,fGQ37O2SAu!#>_%v!#>%/GQ3;O2SAw!#78%x!sD3!#>b+y!sA3BO2SAzQ!-8I,2^!u-3{O1SA|O3SA}!#>~2!$E`$A~!#>~%b!#C04SB0O2SB1O2SB2!+sY%=QA!{?%AQ1=f0!uK$!#X`$g032h!x9$=!tb$GQ8{Q1!%=h&1!+7M&2G!%4&-1!$~\@!$}Y>98Q5A!%,5%7u!+QA+4_!y;$!%14@!u%$!$}`02!+2c$iQ1Sf0!+;g$1O!%nG%!+ih$!#B+$3!v;$!%nC+!|W+!{z+O!+0^08QAuf2O6SB!y0$AxQB!vj'3<!vj0<!vj'QA\QAwf3O6SB4!s[$yQB1f1!s1$}QB0!sf&!zx+A{O2SB5O1!sv/!y0/!/o83SB6!t<+!+5i$A!u}+=Q2Gf0O1Q!sJ+4!{U'|O2QB5Q8SQA{!#Q`D`!#Q`$Qp+02Z!#Q`5Azf0O6!zX%fAf1g033Ef1Q3LQ3LQ4ef0O5O2i2\2Hr!tV$\!s+$0SB7!$~?&i2]3A1!%pW$]i2^3A1!%6U$^i2_3A1!%pK$_i2`3A1!w_%`!$~}+O4i2a3Hms!s?$a!s+:Di2b4__rc!s4$!,E>$ai2c4Hinv!s4$c!&+?$n211100001012!s/$0!#lw$Di2d3Hf!u;%d!sSEe2H!0B@$e!sRC!s+$2!sL'0!sL-123000i2f1e!u-$fi2g4Hsok!s4$gi2h3Hfb!s3$hi2i3Hv!s3%ii2j5Hpin!v3%ji2k4Hsc!vt%ki2l3Hs!v$%l!#}/IA!#R`%@!#UE8C!ze,?!#4o1B8O2SB9!#RL'B9O!#UEOB8!#}+<C!#}+Tei2m2K!{-%mi2n2R!s2%ni2o2Lt!sM$o!$ah$!&}>&:O1Q5jO2!+@A&!+:$&<!#=]%=!#=]~!#=]a;!#=]1;!#=]4;!#eN&B:!#=`/;!#=`W;!#=`';!#=`';!#=`-;!#Gk-B;O3SB<Q!,sG'!+<e+!+<w'!+=1'!,q/,4dQ6fQ!,p_&B=Q6~O3SB>O3SB?O3SB@O3SBAO3SBB!+E++<!,l|/!td$!s0'!,`/+!sB,!,l|0<!,=3>!sH$=O!,kV;;!,=3-!s8-!sn'<Q!,h0,=!#6q$8O!+C[Q=Q!+C[%!#E6&>!zW~!zWc<!zW2<!zW5<!zW+!$A\0<!zWX<!zW+<!zW+<!zW/<!zW0D!&Sa$BE!,gv-!+GG8BD!,ge'!y4$!+GG0<QB;!,g_/B<Q6TQBA!zV0!,g_,;!#<j';O1fNQ!,g_-!zV1!vg'f!,g_@!zV9!sv+!,g_0!zV1WQ!,`:7!z`%1np+027!,`:R!ze'BE!,`:DBD!,`:>!vy%T!vy1WQB@!vy0!,`:,;O1QB:fO!#|N&!#5Y-!,_wF!u1/!,_wBBD!,_w>!u1%W!u11bQB?!,^:5!,_V7BC!#l;0SBF!sC&BCO2SBGO2SB!+[|,!,_V3!tc$!,_Q,7fQ!,]=1B:!t13I!t1':O2SBJO2SBK!+[6+BK!,]8'BFQBGO!$j<%!s7$IQBJO!,]8&BH!,]8,Q7n!sE,!z5%wQ!,U0:=O1Q7kQ7jfEfF!zB$!,TWIBK!v&<SBLO3eQ!,TE$7~Q80Q!,SS&Q84Q!,Q561nO3!tE:87QBLO3SBMeQBM!,Pk,B;!,Pk'B;!,Pk4!y$%b!y$1eQB>!{3/!,Pk-!~j$!s0'!+|u+!sB,!,Pk0<!,PkC!#3-8!sv+!,Pk0;!,Pk3!%TR%!s%%!'gs48T!'?=^!%\|@!,'T$!-wD%Q8:!#PK'SB!,>XC!,O{_!'e{E!'?x,!,NL&!%PmH!s+$!,NN0B!'?r91Hf0Q8MO2SBO!+z:&f3!,Nd&BPQ1GQ7^!,_R$Gf8Q1Hf4!#Rp%5O2SBQO!$Z?%;K!'c}$!,NM=!#H8&!'@TD1H!#9/6O!-Fu,=!s?2!#Q65!,Y902!#9m'6p+027!'d[1!#9rN!,NtCBD!,Nt>!}e%e!}e0B=!,Nt0kO2SBR!,Nt7!s=$O2SBSO2Q1KQBS!s6$!,Nt'5n!xF%!vG-8H!tW&4!sJ<!''x'!,NQC!,NAb!}$-7uQ8K!}$-T!{V+BT!{PO!t{,BO!+{6$8!&W:-!z02!#?|5>!yA+>O1f3!,Mp45n!#c6$78!s1%!#82&PQ!,E=,!,S,/!t$,p!,V$&:!,E=;5nO2Q8SQ5n!#YMD!sx%!'lk$8!#YM4!s0$D!xJ,;O1QBSO2eQ!+}1$B;!zZ$!s1'iO2!z[5B=!#9B0!,>;0<!,>;=IQ!,>;28]Q8^Q!,=>;8bQ!,:/4m!#L-ZBE!,:/DBD!,:/>!}S%l!uv1!,:/0<!,:/;!,A1'!s@'8fQ8gQ!,959Q8qQ!,0wCmp+021!,0wX!v4/~!#EJEm!v4Bn!v41!,0w+Q8wQ!,+U@m!,+U7B;!,+U'B;!,+U4!tD%q!tD1!,+U0!,'2-90Q!,$B'94Q95Q!,#R&Q99Q!+zj@m!+zj;9;eQ9<Q9AO6Q9CeQ!+uV2B;!+uV'B;!+uV,BU!+uV1!uD%u!uD1wQ6yf}!st1vO2QBU!#Ch5w!sb1!+uS5<!+uS=HQ!+uS29GQ9HQ!+tV;9JQ!+s631n!}Q^!+s6CBD!+s6>!u{%xO4eQ!+s1$B<!+s1<!+p^+!s]$!+qG'BBO3O4SBVeQBVQ!+s#1=QBDO!+s#`B=Q!+r@3BW!+r@0=QBDQBWO4SBXeQBXQ!+r;1?!+r;$BY!+r;=?!+r;$BZ!+r;$B[!sG6QO2SB\!+r;$B]!sG6[O2SB^!#si$B_!sG6`O2SB`!+r;$Ba!sG6eO2SBb!+r;$Bc!sG6iO2SBd!+r;$Be!sG6lO2SBf!+r;$Bg!sG6qO2SBh!+r;$Bi!sG6vO2SBj!+r;$Bk!'5I$B!s}$mO2SBnO2SBoO2SBpO2SB!su$rO2SBs!+r;$fQ9SQB[QBsp+01b!s4$]QBrp+01^!s4$_QBqp+01Z!s4$aQBpp+01V!s4$cQBop+01R!s4$eQBnp+01N!s4$gQBmp+01J!s4$iQBlp+01F!s4$kQ!+r;$E!+r;CB!+mR&5x!+nl5BZ!sD,!+nd4B\!sD-!+nT3B^!t$-!+nT3B`!sb-!+nL3Bb!sD-!+nD3Bd!sD-!+n<3Bf!sD-!+n43Bh!sD-!+m|3Bj!u&-!+m|ABteQBteQ9xQ5x!yC%9}O3SBueQBuQ9SQ!+hN$!+h,$!+gX$!+g<$!+fx$!+f\$!+f?$!+e[$!+dw$!+dQ7>!#8D$!+gP$!#E'':!}[$wO2SBx!s[1J!s[-!+gc$!s8'Q:RO2SBzO2SB{!s[07EO2SB|Q1KQ7EQ:WO2SB}O2SB~!t&1U!t&,C!'u'$U!t_0C!s@$!'\,$SC3O2SC4O2SC!s5$6O2SC7O2SC8O2SC9O2SC:O2SC;O2SC<O2SC=O2SC>!+d&3!'m~'!'<D+7O!'mb5Q:uQ!+]S1!sN2!+]P'C>!s/$!+]P+Q:|Q!+Yx2!+SZ7Q;0Q!+Vp28!t48:QC=!s/$!+Vp+Q;2Q!+Tl66!t894Q!+OmC!se&6!tN6<QC<Q!+Om'!+Mz&Q!+JuF!s'$5!+Ju9C;Q!+Ju'!+JZ&Q;>Q!+H=C0p+024!+H=9C:Q!+H=9!+Gb1!+7%7Q;CQ!+Dq6!+4J8BQC9Q!+Dq&f~!si'JQ!+:yCmp!#UD%!#M>$2!+:y9C8!s/$!+:y+Q;MQ!+9G71!uD9OQ!+6i71!uE8JQC7!s/$!+6i+Q;QQ!+4l70!t>9TQ!+2370!t>8MQC6Q!+1O$BxQC5!s/$vQB!#Qt&;WQ!+-F0@O!+-F<!,hG06!tk5!+A=6!#`\&8v!'xs&o!s+$!-C['!1kM&O2!-2^%OO3!,TK0!s/%!-UC$uO2!sn1q!s\%4;!#qn%!,Tt;!+J>5!+IJ%5!s647sO4O4f5!+JD;!sQ'2!sq5CQ1{f5O2!sh'!-Duj2|O2Q5A!-2G+!#bXC!szE;@!sz&!#d+&4S!-Djb;I!+3A_!+Ih88O6!+3Y6!+I0Vi2p4__x!/gz$p!s+$!-3w:!$4~'{f4f1!#Ks&f4Q8QO3!'}L$1Hf4!#dX%Q1Gf9!#di$!#dA&Kf4!+4V6!#d9B!+I:$p!#dE-!#d?8!+zz$C?Q25!#pj%:UO!-E6,:!$yc1!sg-!#]E$@!sq/fHfI!~>-;!#3U4B{QC!s/%yQBz!#8J11!+}y/!+5O+!#3<%!+,%7Q;ZQ;[f0Q:Q!sT@!tM&~QC3!s/$|QB}!tM5:U!#`0$:UfG!t<9]Q;^f0Q:V!sJ6!t2%C2Q!&M<$C0QC1!t23!#_8&!vV0O2!s<,p!+w+$!#5qD!#oI';E!#o>\!#n^f!-=F,!+-r`!uX3BOQBPQ8CQ!+-ITf0Q!{;%!{W6!w2,f5!zl-!#wn1!+--MQ;aQ7F!+&W$C!'rp%C@!+#i97F!+&W$CA!sO&A!sO>GO2SC!+1M$QCB!sO>HO2SCC!sO&C!sO>IO2SCD!sO&D!sO>JO2SCE!sO&E!sO>KO2SC!'tK%CF!sO>LO2SCG!sO&G!+&W97F!+&W$CH!sO&H!+%X97F!+&W$C!'t_%CI!+&W>7F!+&W$C!'t0%CJ!s}>PO2SC!'sb%CK!+&W97F!+&W$CL!sO&LQ!+&W87F!+&W$CM!sO&M!+&WICNeQCNeQ;sQ7FQ<6O2SCOeQCOQ!'}b:!+2M:;b!'}S&C!'ph%CP!'zO0CQ!su$!s{S!'}K,CR!t$&R!'|N0CS!t$X!'}K$CT!s{&T!s{2U!s{X!'}K$CV!s{&V!uz2W!#R&%XO2SCYO2Q!'z$$!s~+!'z/<!sI0SCZ!t/&Z!'z61CQeQ9SQCSQCYQ!'|2%W!t'BH!sI1SC[!t'&[!'|21CS!t'%UQCXQ!'}7-@!'}7D!t'+!+M3$QC\!t'3U!t'%WQ!'}7';b!v-=!sB%SC]!su&]!v#3W!'}7=Q<LQ;c!'yo&C^!sj&^!'yoB;c!'yo/C_!s_&_!'y;B;c!'yo&C`!sZ&`!sZG!'yo$Ca!sZ&a!'yo;CbeQCbeQ<SQ9oQ<VO2SCceQCcQ9S!'qI+AQ;cQ<]O4SCdQ!'qb-!s?%`O4SCe!s?6dO4SCf!s?6hO4SCg!{;&hO2SCi!#Ye$<pQ!'qQ&Q<rQ<sQ!,;o6Q<wQ<yQ:!'l4A;c!$?Q$Cj!'l40Cj!'l4+O2eQ<}!tc$!'l++Q=0!&SN+!u$$!'kY&!s1%!&S@3Cd!zC%eQCiQ9SQ!'k>$!'CV4A!'k-0C!-mM'Q=>Q!'fp-9O2SCl!up0!'fp$CkQ=E!&d=+A!'eG-Q=GQ=H!vP9=LQ=M!vP2!&`M%=YfYf1Q=jQ=^!&]:M!'S<'JO!$D|%C!'Of'!s>'O2Q!'S1'@CO!#JK/SCnQ>B!tX$!&YtwCj!'HD$Co!xg/3lO2SCp!$,&&!wl:2GQCoO1Q!'H/:!{+%!'H/,!'Gy-!sC$!'Gk&!s1%!yG5!'1E$CfQChQ9SQ!'GG$!'3L4A!'G<0Cq!yG+>NQ>PQ!y:5>JQCqQ!'BU-A!'BU-Q>RQ>S!y:9>UQ>V!y:9>X!y:$!';@RCmQCnQ!'79{Cp!~20!'79B!xF%pO1Q!'7%:!xF%!'7%,!'6s-!xF%b!xF,!'6e5Cf!xF%g!#N$%!'6A$!&vE4A!'660Cr!xF,jQ>m!xF7dQCrQ!'1+-A!'1+-Q>oQ>p!xF:sQ>t!xF3!'&K$>y!xF$!&~DR!xF%!&z=~Cj!&z=$Cs!xQ0!&z=B!xQ%sO1Q!&z,:!xQ%!&z,,!&yw-!sC$!&yi&!s1%!xQ5g!#>`/!&dM'!sb$!&cv%!&dB?!&d1+SCtO4SCueQCuQ!&d&+Q!&c}74dQ!&cT%CvQ!&a_'Ctp!&eq$TQ5uQ<U!&^A/BQ31Q?TQ?UQ?VQ?YQ?[Q!&LTJ!&LK-SCwO3Q?^QCwQ?bO9SCxQBWQ4cQ!&G@3!s@$O4SCy!$KZ$?eQ!&G;1!u4%!&G6,Q!&G1$<TO2QCt!&G1/Cy!&G1$Q!&CG<Q?qQ<MQ?sQCxO1SCz!&?_7Q?uQ?vQCz!yQ$3MO3SC!$l>&!&96'F!%miACQ<MQCx!%e[6D!w8&C!%9~0!&0}&<MQ?z!to&!$7#$?|Q<M!sX%?}!s@&}O!%w}-!|4&2!&?-:E!$\r%?R!$Z-$?S!$YW$C~Q!u{0!u^5G!u^BDQC~!u^:E!u^&D!u^9C~Q!uV,C~!ss&!uN9!$j>>@3!$j#/f!112$Q1EfIO!$iZO!$j['!15{0!#|F$!$ip1@1O!%gmR!wY+@0!w;4!&?iB!w#-!&?O8!vh,!&?O&!vh4!y#0H!$bs~!$bsaFO!$bs0!s6,!$[q'FO!%%'5!sN$!$bpSF!#Sp'F!#Sp'FO!$bp,F!$bp-D!x&$1!|?5!$ot'J!|?BGQD0!|?:H!|?&G!|?1!&7G&D!xU/D!sP&!xU2!$sOIK!t8&J!%Fu$D1!|Q1!%q4'fM!|QZI!|QE!vM%Mf1O2SD!%qLUqQ@9QCz!&3Z,!wS+@?QD!wJ?J!{l&K!{l~!{lcI!{l2I!{l5I!{l7I!{lXI!{l+I!{l+I!{l/I!{l03!{$/D!%IG+!&3Q&D3!zi/3!w:%!zi3!w{3!&3H&N!|PBKQ@>!|P:L!{>&K!|P1!&/d'>!#6#->!sP%!te0!|NJ!1>w%2!1>w$SD!&NF0fQ!|N+Q!|NZ!1>jJ2!1>jY!w>/HQ!&7T?N!|;&O!|;~!|;cM!|;2M!|;5M!|;7M!|;XM!|;+M!|;+M!|;/M!|;05!|;0!&Mv+!&/C&D5!|;/5!w:%!zT1!wV/O!wV&P!wV~!wVcN!wV2!s6,>!wG1N!wGXN!wG+N!wG+N!wG/N!wG06!#349P!}|&O!#340!&/4&D6!w^/6!sP%!w^-!#32I!1B4%2!1B4$SD7!#320U!#32'U!#32Y!1B#J2U!&-}`QQ@J!{107!vQ+!&'D0S!zX~!zXcQ!zX2!s6,!#30'Q!#306Q!zgXQ!zg+Q!zg+Q!zg/Q!zg08!z//8!yK%!z/0!yr3T!yr&S!yr&9!wX+=!%|J-!w[&!%nv9R!yV22O!%k;/!%u01!sT:!%hw,@N!sG2!u6'SD:!&&n1!u#0!#=:%O!&#G-O!u1%?Y!u{3!&2Y,>!ua3T!ua3@L!uKBS!uKEP!uK:!|\%!%~C$D:Q@`Q!%}'7!&%,,@f0Q@_!se+!%zd6!&,~,?Q33Q@V!ut'!%tx%]!%tx+!%zv,!%r<,@n!%wM,@pO!%sI7!%vl$\O1O2SD;fX!tN,!t|-!sz-[Q5PQD;!s{&^O3!td2p!td-!%wV+!%o\&@x!%u+&!tY6!%oI,!%|^3SD<!tj/!uf=!uK-o!sa$!tw$D<!tw01{Q@fQ1!%tX&!%us,!%t>/p!%{h&!%t1&!%uW/!u8-4f0Q@eQ8SQ@!'pt&!$n1=Y!$52$!z4&!%s:;!v\5!tc+!&',,@e!{<'@wO!%s46!2E~2!zu,Q!%s#=A!#Ou1^!#:A'^!#:AM!%jJ33OQ!%j5:O!#9u7!%r/7@yQ!%q\-f]!tk+]O!%q71!%pz$!%pe$!%pP-!%pF$@z!#;p3!%p=']!%p=Sp!&&/0@rO!yM6SD=Q!%on'!z73D=!wa'!uQ$QD=f\O2SD!-A0$Ef\!uU+!%o_%!%oJ$!%o5$!%nx-!%nn$@r!uU5!%nb&\!uU=SD?O2SD@O2SDA!%n_&D>QDAfRQ9S!tW'D@fQQ!%nc+D?Q!%n^$Z!%n^'U!%n^%!%_F%!%n-1Z!#>a~!#>aaX!#>a1!s6,@u!#>R/X!#>RWX!#>R'X!#>R'X!#>R-X!%^d/!%md&QA[QA\O6Q!%mD'!%lq1[!vq~!vqcY!vq2!s6,!#BT'Y!#BT6Y!w$XY!w$+Y!w$+Y!w$/Y!w$0!%lc$AcQAdQA!zp$!%l;&!%kh'AXQ!%h&'QAkQAlO6Q!%gb'!%g7'AaQ!%cQ2A<O2O1SDBQ!%c1'DB!%c10DB!%c1$!%bq$!%bY$!%bD-AzQA9O3SDC!~+1~Q!&%V2SDDO2SDEO2SDFO2Q!%^#'DFQ!%]V'DE!%]V$DCQDD!%]V37O2SDGO!%]V2ArO1SDHO!%]@17Q1!%]@1!sJ+!%]@'9O2QDGQ8SQA7!#;fD^!#;f$O!{o%!%]@;!%\f+!sB$]!s+$^!s+$!$##$!%\J/!s8$!%\C;!s+$!%\;%!s+$c!%[2Gd!sLH!%[~c!tl$!$Jc$g!s+$!1+&$i!s+$j!s+$!%\7$!%[K9!0VP+fA!#;q'AO1Q!0TY:ei2q2Ge!s5$qf0O1n200212B!tg%2!tp$!s'$i2r2b!to%r!s+$Bi2s2K!w5%si2t2R!s2%ti2u2E!s2%u!sD%!s>'v2K!%^+$vi2w2R!s2%wi2x2K!we%xi2y2R!s2%yi2z2E!$#0$zi2{2E!%@x${i2|2s!t-%|i2}2s!$PH$}i2~2s!sV%~!#T]H1m!#Mi$1lQ3!0~b9k!$Qa$G!0~b+kO1O!#TjW!0xF3!#Tj:1o!%^cV302BRpB2130i313BC!sB$31i323BC1!s3$!z9,0!z_5212Di333C8!s3$33i344C13!vq$!+Yt$33i354C12!sH%!}h$34i365C59!sO&6i374C17!s4%7i384C15!s4%8i394C176!s4$9i3:3_H!ti%:i3;2MS!s2$;!|07!|V/i3<3_H!s3$3<!sSE=2_H!sR$=!sRE>2Hz!sR$>!~'?!vJ%?3Khs!sS$?i3@3Kw!s3%@!w+?!t4%A3Kwr!sS$A!sSEB3Kin!sS$B!sSEC3Khl!sS$C!sSED3Kp!sS%D!sSEE3Kw!sS%E!ve?!v9%F4UINP!xU$Fi3G4UPV!xq%Gi3H4UHD!s4%Hi3I4UST8!s4$Ii3J4UST!~G$3Ji3K3US!s3%Ki3L3US!sN%Li3M3P25!t[$Mi3N3P24!s3$N!w{+!u=<O3P23!sS$O!#7UBi3P3P2!|V%P!yQEQ3P2!{3%Q!sSER3P2!{#%R!sSES3P19!sS$S!sSET3P18!sS$T!uWEU2P!uV%U!t#EV2P!s~%V!sR=i3W3HL'!wm$W!#7+EfG!&We%2~Q!&&g%<Q2~O2dO3Q1=ef!'Ai$!sU+1Q@b!s>$0!#MW/f0Q35fE!#7S/!s5$!#7P1!#@M%Bf1QA^!&>>%!s>3U!&>;%!s>3gO!2wh51QAnO2!#85'f!$+}9!$37,!38l$Ag!s/'n!s/'U!s/'^Q!398-3HQ!&,x+H!v7%!sF0I!sF-I!sF&!39O/!$4G%!#9\+A~!#9SSX4Lil!#8D$Xi3Y4Lai!s4%Yi3Z4Ln!s4&Zi3[3Lhs!s3$[i3\3Lw!s3%\i3]3LIN!s3$]i3^5Lstrm!s5$^i3_3LHD!s3$_i3`3LPV!s3$`i3a2LW!s2$ai3b2LS!s2$bi3c3Lsp!s3$ci3d4Hin!#6|$di3e4Hst!#6]$ei3f4Hms!s4%fi3g3HB!#9\$gi3h2HL!s2$hi3i2HK!s2$ii3j3HRI!s3$ji3k2s!~4%k!v-$Gi3l4reg!t<%lo").
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sl3 : forall regs m s,
  RI m s -> CSTL s -> LREGS regs -> getr regs 10 = zw ws ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x17c)) : word) m s6u_rom)
    /\ LREGS R /\ getr R 12 = zw (PV + 2 * ws) /\ getr R 13 = zw ws /\ getr R 10 = zw ws
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s HRI HK HL H10. open_fw. open_lregs HL. open_ub HUB.
  pose proof HRI as (Hz & _). cellS Hz dsl_prev C112. trim.
  run 20%nat [false; false; false] [RVal (EVar 35)] [(10, EVar 39)] NoBounds (@nil Z)
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A12; change (2 ^ 1) with 2; f_equal; lia|].
  split; [exact A13|]. split; [exact A10|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hx : forall regs m (s : deflate_state) more,
  RI m s -> CSTL s ->
  LREGS regs -> getr regs 9 = zw more -> 0 <= more <= 2 * ws ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1a8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x1b0)) : word) m' s6u_rom)
    /\ RI m' (set_slid s 1) /\ LREGS R /\ getr R 9 = zw (ws + more)
    /\ (forall r : reg, reg_in r [9]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s more HRI HK HL H9 Hm. open_fw. open_lregs HL.
  pose proof HRI as (Hz & _ & _ & MS & _).
  pose proof (RI_slid m s 1 HRI HK) as Rs.
  trim.
  run 5%nat NoDirs NoReads [(9, EVar 41)] [(41%nat, 2 ^ 17)] [more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|]. split; [exact Rs|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (9%bv : reg) as A9. rewrite ?szwrap32_small in A9 by lia.
  split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition slide_clob : list reg := [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)

Lemma slide_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs -> BSI s ->
  getr regs 10 = zw (ds_lookahead s) ->
  ws + (ws - 262) <= ds_strstart s ->
  let n := ds_strstart s + ds_lookahead s - ws in
  let s5 := slide_fields (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x1b0)) : word) m' s6u_rom)
    /\ RI m' (slide_hash s5) /\ CSTL (slide_hash s5) /\ LREGS R
    /\ getr R 9 = zw (ws + moreof s) /\ getr R 11 = zw (ds_strstart (slide_hash s5))
    /\ (forall r : reg, reg_in r slide_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HUB MEMCPY PV2 ROM_local.
  intros regs m s HRI HW HK HL HBS H10 Hsl n s5. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  (* [comment removed for export] *)
  destruct (h_slide regs m s HRI HW HK HL H10 Hsl) as (R1 & Hms1 & HL1 & A1 & A10 & A11 & A12 & A9 & Hfr1).
  (* [comment removed for export] *)
  destruct (slide_copy R1 m s n HRI HW HK HL1 A1 A10 A11 A12 ltac:(lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & Hfr2).
  set (s1 := set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in *.
  (* [comment removed for export] *)
  destruct (sl2 R2 m2 s1 HRI2 HK2 HL2 ltac:(subst s1; unfold BSI in *; dsred; lia)
              ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia))
    as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & B13 & B12 & B10 & B11 & Hfr3).
  fold s5 in HRI3, HK3.
  (* [comment removed for export] *)
  pose proof HRI3 as (Hz3 & _ & _ & _ & _ & _ & MH3 & _).
  destruct Hz3 as (_ & _ & _ & Hh3 & _). unfold dsl_headA in Hh3.
  pose proof HK3 as (_ & _ & Khl3 & _). rewrite Khl3 in Hh3.
  assert (Hhb : forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s5) i < 65536).
  { intros i Hi. replace (ds_head s5) with (ds_head s). apply (wf_hb _ _ _ HW). exact Hi.
    subst s5 s1. unfold slide_fields. destruct (_ <? _); reflexivity. }
  pose proof HL3 as (_ & _ & _ & _ & Q20 & _).
  destruct (hl_loop HD ltac:(lia) true
              (Z.to_nat hs) R3 m3 (arr_get (ds_head s5)) hs hs ltac:(lia) ltac:(lia) ltac:(lia) Hh3 Hhb MH3 B13 B12 B10 Q20)
    as (R4 & m4 & Hms4 & Hc4 & Hag4 & Hgr4 & Hfr4).
  cbn [hlPC hlPCX] in Hms4.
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
  pose proof HL5 as (_ & _ & _ & _ & Q20' & _).
  destruct (hl_loop PV ltac:(lia) false
              (Z.to_nat ws) R5 m4 (arr_get (ds_prev s5)) ws ws ltac:(lia) ltac:(lia) ltac:(lia) Hp4 Hpb MP4 C12 C13 C10 Q20')
    as (R6 & m6 & Hms6 & Hc6 & Hag6 & Hgr6 & Hfr6).
  cbn [hlPC hlPCX] in Hms6.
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
              ltac:(rewrite (Hfr6 9%bv eq_refl), (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl), (Hfr3 9%bv eq_refl), (Hfr2 9%bv eq_refl); exact A9)
              ltac:(unfold moreof; lia))
    as (R7 & m7 & Hms7 & HRI7 & HL7 & D9 & Hfr7).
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
  split; [exact D9|].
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
