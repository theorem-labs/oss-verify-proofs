(*         (ZD2_P, deflateSetDictionary,           ): part C, setdict's fill and insert loops on the dsl plain image,
   from the first fill_window call (deflateSetDictionary + 0x1ac) to the final stores (+ 0x250):
     fill_window(s); while (s->lookahead >= MIN_MATCH) { <insert loop, SetDict6pB.is_loop>; s->strstart = str;
       s->lookahead = MIN_MATCH - 1; fill_window(s); }
   is Deflate.setdict_outer (Z.to_nat (avail_in + 2)) (fill_window ds). The P twin of                 P's code keeps
   the loop's fields in registers (loaded at + 0x1c0), tests lookahead against s5 = 2, and P's fill_window needs no
   block_start room, so the outer invariant is fill_window's precondition, a 16-bit ins_h and high_water. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap SetDict6pA SetDict6pB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.   (* image free *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SetDict6pC () := KReplay.lz_vm "#$q7C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P:SetDict6pA3SRI!swp2SC!u}mFillWinModel5fw_wf!uu^!w'@9ds_w_size!t-y<ds_hash!t1$!y`25Logic2eq00C8!tK[PropExec4getrK!{4D!|I>1Z!|B/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp`!yU'em5fp_sp!{Oa2DP5DPImg5psegs!x383and00C56Stdlib6ZArith6BinInt1Z2le!sB<3po!udk4fp_S!xO@1!tU=add!tU_8DSLayout8dsl_SIZE!uKnW!vx>t!u+ip_window!v?=mul!zTnPV!u-h6p_prev!tgnHD!tgkhead!tgj7fp_strm!tik!srdZ!yN'z!{Tq5fp_IN!tih5zp_in!#:uk6ZIface7arr_lenI!#3m>!#=Cy8cs_input!t,y7ds!y/%!#@Vw6wf_wsr!y>nwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{]o!u34a!u3z;cs_avail!u4|8wf_inlen!zBj3zs!#<k_6MemRel9!s7$_o!~5^!#KW+!tl&6Ap2LFC!#C17notK!#O9B2!#Hy9x00I!#HyZ6CatSim6msteps!#Ijgmks!vSf6Segs6p7s6p_rom!#RN;4bool!#Fd=3leb!#M\|looka!#?9b9!#K'$Tac6reg_in!xx<4list!#M#3!sF31K!vKA2!#A6mmapS!|}f6mapped!#O4@;bv_unsigned!#6I|ws!t&~l!zIy9ds!#JH&!#>e}z!u3y>!u3+!#XAq!wD3p!wDz7ds!#L^$!#;g{wmask!yQ~_!t-$!#6A;sub!w\}h!|~~h!x`~head!x`}h!x`}!#a4'!t1q!u8/9!xF$hif!#M'y=!#cG'!t2q!#5J2ins!}+}inser!v?z;!#PD$star!v=z7wf_look!}s}sl!t&}m!xFz>ds_match_!wA~5wf_ih!u7y8!zW%_h!#7;}w!~s~igh_wate!#V#}t!#Sr}tota!#Sr|7wf_wrap!u6y7ds!t+%!#d=f=dsl!#Mt,!#RW65proj1!t<h;dsl_scalars!swm!#FS$A!swh9dsl_prev!sunheadA!#fTg;z!v^j!sw'9zsl!#e+%!#Pkd4cell!#Rr;3na!#SY>!sE$!#tP<8leb_spec!#WG;8BoolSpec00!t3,5Lists7ListDef6Forall02I!uc_!#VD$8sidecond00C!stgc_denot!#X-h3mkEC!w0<app!#Y=iNoVals!#b0jfam!uujF0'K!xQo5!st_!$$j,4expr02!tjp!#\tB1K!$6]?5Instr;branch_!udv1!#3`e<cell_read_at!#:C78eq_ind_r!#f:7!$-C$0I4!#3d%9micromega:ZM!s1';!#3y$!tp$!$7_=!#a2$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!yv%!tXK!sQ77EnvRing5PE!{b%!stC3Op2!{;?!u'$1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$4n72eq!t<8!sr-=!sr0C!xi<4find!#;$;6modulo!sF=of_nat!sF<9mod_smallK!{MM!wUE5Psatz06!sOK!sxL5!sOK7!uFN1!}M@3!sD@1!}MF8!{HE3!{HI3!spE5!sIE!u&G5!sJF!u'J!t`F7!#u0d3rd!#zD`!$>K,ed!#x=C1!$KF:?!s<26BvBase=bytes_le_to_Z!#EBB1!#DLe9scs!#DMn=!tj%_of_rev!#5M73and!u2a!t=,7pins_ok!#:#<prod00I!#?]n0K!t<A1!yxkvv!vDi8vb_goalsI!#M9?!$5tl;Lmatch!#j%%b_range!t+x2wb!u+yp!u+~l2pb!y:j3vf!|Yj8f!y;&!}Pjrg!su$!#Rne6region00K!srm!#6:f7flat_ok!#Rm<snd!t6f6sok!t5@fs!#7di8!w{&!xrj;symex!#G$$!|V\!$Zs5B3sdC!tqi4RVal!ynf9sym!$^O%1!{Ygsentry!#:W`!ti5!#\>f3run!y5j!uZ$!ti%!{C<6length!$IM=N00!$3;@5bv_eq!~Ogregs_ok!~2h_reg!#6jjchange!$9xi7sr_pins!u\f5sr_i!#5Yginv!w?i4s_pc!snf9mem!#G_d!vF+_log!#U{9x01!#]-;tra!woh6sr_ge!#9<i:!$@Q$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma sdo_stay : forall f s, ds_lookahead s < MIN_MATCH -> setdict_outer f s = s.
Proof using .
  intros f s H. destruct f as [|f]; [reflexivity|]. cbn [setdict_outer].
  replace (MIN_MATCH <=? ds_lookahead s) with false by (symmetry; apply Z.leb_gt; exact H). reflexivity.
Qed.

Section SDC.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Hypothesis HFW : fw_pre DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc 192 mem S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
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
Local Abbreviation LFW := (FillWin6Ap.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6P_LO <= x < IMG6P_HI -> False.
Local Abbreviation SRI := (SetDict6pA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6pA.SC ds).
Local Abbreviation sd_fw :=
  (SetDict6pA.sd_fw mem S sp p zp ds ROM HFW Hwrap0 HD2 PV2 ROM_local MEMCPY MEMSET ADLER HLFimg).
Local Abbreviation SRI_strstart := (SetDict6pA.SRI_strstart mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation SRI_lookahead := (SetDict6pA.SRI_lookahead mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation is_loop := (SetDict6pB.is_loop mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation IREGS := (SetDict6pB.IREGS S sp p).
Local Abbreviation IINV := (SetDict6pB.IINV ds).

Local Ltac open_fw := open_fwpre HFW.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(* [base] = the pinned registers: SetDict6pB.SP inside the loops (s6 = 2 at zlib 1.4), SP0 before them *)
Definition SP0 : list (Z * expr) := [(8, EVar 32); (2, EVar 33)].

Local Ltac run base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6pB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs SetDict6pB.sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac prep HRI :=
  open_fw;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  assert (MS : mapped _ S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx); clear MS0.

(** the model side of the outer loop: fill_window's precondition, a 16-bit ins_h, high_water in the window *)
Definition OI (s : deflate_state) : Prop :=
  fw_wf ws hs s /\ 0 <= ds_ins_h s < 2 ^ 16 /\ 0 <= ds_high_water s <= 2 * ws.

(** the outer loop's registers at + 0x16c (1.4): s0 = S, sp, s6 = 2, a0 = lookahead *)
Definition OREGS (regs : bvmap 5 word) (s : deflate_state) : Prop :=
  getr regs 8 = zw S /\ getr regs 2 = zw sp /\ getr regs 22 = zw 2 /\ getr regs 10 = zw (ds_lookahead s).

Definition oe_clob : list reg := [5; 10; 11; 12; 13; 14; 15; 16; 17]%bv.

(** + 0x1c0 .. + 0x1e8: ins_h, hash_mask, hash_shift, str = strstart, w_mask, window, prev, head, end *)
Lemma oh_entry : forall regs m s,
  SRI m s -> SC s -> OI s -> OREGS regs s -> 3 <= ds_lookahead s ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x194)) : word) m s6p_rom)
    /\ IREGS R s (ds_strstart s) (ds_strstart s + ds_lookahead s - 2)
    /\ IINV s (ds_strstart s) (ds_strstart s + ds_lookahead s - 2)
    /\ (forall r : reg, reg_in r oe_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HK (HW & Hih & _) (O8 & O2 & O21 & O10) H3. prep HRI. open_wf HW.
  assert (HIV : IINV s (ds_strstart s) (ds_strstart s + ds_lookahead s - 2)).
  { unfold SetDict6pB.IINV.
    split; [exact Vhshift|]. split; [exact Vhmask|]. split; [exact Vwmask|]. split; [lia|]. split; [lia|].
    split; [exact Hih|]. split; [exact (wf_wb _ _ _ HW)|]. split; [exact (wf_pb _ _ _ HW) | exact (wf_hb _ _ _ HW)]. }
  cellS Hz dsl_ins_h C128. cellS Hz dsl_hash_mask C140. cellS Hz dsl_hash_shift C144. cellS Hz dsl_strstart C172.
  cellS Hz dsl_w_mask C88. cellS Hz dsl_window C96. cellS Hz dsl_prev C112. cellS Hz dsl_head C120.
  run SetDict6pB.SP 14%nat (@nil bool)
      [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 34); RVal (EVar 35);
       RVal (EVar 36)]
      [(10, EVar 46)]
      [(41%nat, 65536); (42%nat, 65536); (43%nat, 32); (44%nat, 65537); (45%nat, 32768); (46%nat, 65537)]
      [ds_ins_h s; ds_hash_mask s; ds_hash_shift s; ds_strstart s; ds_w_mask s; ds_lookahead s]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  symex_reg HR (5%bv : reg) as A5. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14.
  symex_reg HR (15%bv : reg) as A15. symex_reg HR (16%bv : reg) as A16. symex_reg HR (17%bv : reg) as A17.
  split.
  { unfold SetDict6pB.IREGS.
    split; [rewrite (Hfr 8%bv eq_refl); exact O8|]. split; [rewrite (Hfr 2%bv eq_refl); exact O2|].
    split; [rewrite (Hfr 22%bv eq_refl); exact O21|].
    split; [exact A16|]. split; [exact A17|]. split; [exact A5|].
    split; [rewrite A10; rewrite ?szwrap32_small by lia; f_equal; lia|].
    split; [rewrite A11; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [rewrite A13; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [rewrite A12; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [rewrite A15; rewrite ?szwrap32_small by lia; reflexivity|].
    rewrite A14; rewrite ?szwrap32_small by lia; reflexivity. }
  split; [exact HIV | fr_weak Hfr].
Qed.

(** + 0x238 .. fill_window: strstart = str, lookahead = 2, a0 = s, the call (ra = + 0x248) *)
Lemma oh_tail : forall regs m s v,
  SRI m s -> SC s -> getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 22 = zw 2 ->
  getr regs 12 = zw v -> 0 <= v <= 65536 ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x1e4)) : word) m s6p_rom)
                 (mkst R ((waddr! AddrP.f_fill_window) : word) m' s6p_rom)
    /\ SRI m' (set_lookahead (set_strstart s v) 2)
    /\ getr R 1 = ((waddr! (AddrP.f_deflateSetDictionary + 0x1f4)) : word) /\ getr R 10 = zw S
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s v HRI HK O8 O2 O21 O12 Hv. prep HRI.
  run SetDict6pB.SP 8%nat (@nil bool) NoReads [(12, EVar 41)] [(41%nat, 65537)] [v]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|].
  split.
  { apply SRI_lookahead; [apply SRI_strstart; [exact HRI | exact HK]|].
    apply SetDict6pA.SC_strstart. exact HK. }
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A1; apply bv_eq; vm_compute; reflexivity|]. split; [exact A10|]. fr_weak Hfr.
Qed.

(** + 0x248: a0 = lookahead; loop again (+ 0x1c0) while 2 < lookahead, else on to the final stores (+ 0x250) *)
Lemma oh_check : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s ->
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 22 = zw 2 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x1f4)) : word) m s6p_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word)
                       else ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word)) m s6p_rom)
    /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  ltac2:(KReplay.run1z (kr_t_SetDict6pC ()) [] "#'Dtp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR$O1S17!s,%8O1S19O1S1:O1S1;O2S1<Q1;g003LS1=Q!sp&!sU&>O1S1?pB1!td%3ng005TS1@p,3memp,1Sp,2spp,1pp,2zpp,2dsp,3ROMf1f0O9g006e!s<$f1O2g0085g009SS1A!s<$O1g00;3S1B!s5&f2O3g00<VS1C!tg%=0S1Df5g00>7S1EQ!uk$>ZS1F!tv$S1Gg00?8S1Hg00?TS1IQ15Q1GO2dO3!tB$@7S1Jp,1SO1O3Q!s~$Q1Df6Q!st$Q1F!vJ,S1KQ1HQ!sj&K!sj&Q1J!u^$!sf17!sf11Q!wZ%LO1S1MO1S1N!sq-N!sq,Q1KO1S1O!u_$AAg00BNS1P!sn'2!st'!s+/!s%2!sM/!u-&QO1S1RO1S!u]$!s$+S1T!s5/!s9%U!t:7!s/%TO1S1V!sW3W!tk:!sO4X!sO1!tY+S1Y!yJCHFWO<g00C[S1Zg00D6S1[Q1Y!w@%2S1\Q1[!s3$g00DRS1]Q1K!t=$!v;2!v/&^!tH'_O1O2S1`O2S1a!y#$DoQ1PQ1UQ1WQ1XQ!tjJQ1ZQ1[g00F;S1b!yf$2S1c!s:&YS1dp,1Sg00G6S1eO2S1fQ1`O2!tA$HD!tAZg00IPS1gQ1bg00IlS1hp,1p!uJ%iQ1[Q1dQ!s:'g00K:S1j!v8$!|p'O2S1kO2!tZ$S1l!t]$KW!ux]!tX%LdS1m!tX,n!tX'!s:&Q!tA+!t>$N0!t>cO=S1o!t>,p!t>'!s:&Q!uk&!#3N&O2!tM/PI!tMcQXS1q!tM,r!tM'q!w?+Rd!t@/T2!t@cU?S1s!sI$!tA%tQ1g!tA$!s;'g00VJS1ug00WbS1vg00X@S1wg00Y_S1x!v$'!sd$y!xo+z!tn$[=!y7,!vT,!s,$g00\Z!u4WS1{O4!u9'!~e/9!}?%|O1S1}O1S1~!z\020!sX$!t],!sb/!s%+}!#3n,2!s'$2O1S23O2S24!uJ$]g!uJ<Q!ti23!sH/O2S25!s@$B!tQ1!t0%6O1S27O2S28!t5$_DS29!t8C!x3&``S2:Q!wR-S2;!sk$bAS2<!t}Ibg00c]S2=!sn1>O2Q1gQ2>Q!#5`+8O1S2?O2S2@O2S2A!t9$e?S2B!t~FdQ2;Q!s}%yO2fAQ!#=~HCfBO9!#4W$f^S2C!yP/fD!sb%!s]&fC!sP'giS2Dg00i6!t'3dsO4S2E!tH%fDO3!u}$;g00jFS2FQ1CQ1?!sD&0!{k$j_S2GQ1>O1S2HO3O1S2IQ!sP'fFf1O1Q!s?%!#@X$i201xpB1120!u9&D!#36$g00kAS2JQ1<!s%$Zg00k[S2KQ1Pg00ldS2Lp,2fxfGQ1EQ1:!zh-!#=:7!#=U-2Q1^O1S2M!{',NO1S2OO1!s$3S2PQ1HO3S2QfFg00mkS2RO5Q!tL'0g00o<S2S!v6%o\S2T!#;O&!#;C$2Ug0109S2VfEO1O2!t}7!u'/2Q!tV9W!tV&X!sg:!s%/1Q2N!sj5O1S2Y!sl&Zn010!s#$20000fFQ2RO5!xP&!#B4&0!#B404!si%[!si&\O2S2]Q1JQ!uQ&1O3Q16Q15O1S2^Q1CQ2Sg011\S2_f0g012iS2`Q2^Q2\g013IS2aQ2!wP$bO3S2cO2g013iS2dO3S2e!tW,2f!~w$fQ1DfIf1O2O3!yV'11r!yV$!yL$i221RpB0122O2f0Q!{h2F!{h1E!{h$Q2DQ!{J+G!{J'Q!zv/I!zv4!zq0G!#;%&!sr1H!sr8J!srAH!y9$!{^-Q!{Y$!z-+KQ2QfJQ!zB1Q!z=$Q2TQ2UQ2VfI!sk%XQ!xU4J!xU4!x0+I!x0&2^Q!wA+!w8%M!w8/!w3,!w-/!um-J!um8M!umAK!|$%!s]4N!s]ALO1!vJ>OQ2QfN!vJBM!vJ<N!vJ=M!vJ<Q!vJD!uX2P!uXAOO1g014!#AjWg015XS2g!sS,Q1eO3!|b$ZQ1[!#GI$16bS2hQ1:f0O2S2i!#:i%iQ1fO2O2f4f1f2f1f0!|o%32Hx!uD$3!s+$0Q2gQ1;fRf0O1!s8%!t7+S2jeQ2jg017L!#;:6fQfNO4!u~$vQ1AfQO1!#?r,3g018h!s^8RfO!s^,uQ1vg01:DS2kfR!y^%k!sd$;d!sd8SfP!sd'g01=AfS!#GI$3g01>f!sY8TfQ!t?4@BS2lfT!t?%!u+0A`!sk8UfR!tF-C?fU!xJ$D_S2m!#BP13O!y\$g01E!#@#7fVfS!t_,BfV!#Ay/3g01FX!s^8WfT!u?4H4S2nfW!u?%!sk0IR!sk8XfU!u?-K1fXO1Q2m!#C91!u:,LT!sm8YfV!#B7/1N4S2ofY!tW%gQ!s2%Q2?!#>N$1O!uI9ZfW!sm1Q5S2pfZ!sm%[Q!s2%g01RUS2q!s>%!sv$T7!sv8[fX!#Dc&Q2Vf[O1!sT$UU!sT8\fY!#C9+qf\O1Q2Vf\!zE'2g01W1!s`8]fZ!u-1XMS2rf]!uu+!s2$Q2@!t}&Z2!sm8^f[!sm1[NS2sf^!sm+!s2$!sm,\m!sm8_f\!sm1^IS2tf_!sm+!s2$!#F],9O1O2S2uO2O2Q!#HR8f`f]!vi,:Q1xf`O1!#6n$!{=9af^!tT-Q2=Q1xfa!#?]$v!tW&v!uB&Q!#Go8fbf_!wX,!tC$bO1O1!ss&b!tO&!{c$Q1w!s:-!v=$_!v=9cf`!v=1aIQ1xfc!ti%w!ti&wQ!v-%g01bk!sn8dfa!sn1dIS2xfd!zk+!s2$Q1K!sm&eg!#@O/f!#@O&feg01g:g01gU!sH;O8Q1Zg01hfQ1P!s?$pfe!tL$g01j7!s;6kF!s;6lU!s;$!#Se'!#9^%1SQ1xfeO1O6g01m!t2'2zp!s>'4O2!s$%fOO3O9g01o5!sq&d!sf%!#F@-!#HZ,yO2S2zg020=S2{Q!s%'g020\S2|!sK%}O1S2~O1S30Q2V!t?$5g021;!#=n%f!}n%21]S31!vy$!s=,!ws$!s2$Q2UO2!#>K+!sD$O3!s7,g!zl%SQ!sj/h!sj-h!sj+!#?m;mQ2QflQ2RO5S32!#?p2f!#?c8l!#?c<k!#?c;o!#?c6S33!#?f,!u=-i!v@&2AS34g022bS35g0240S36Q1Pfkg025<S37flg026FS38Q1vQ2`Q1v!x/$!s0&2sp!s1%!#^:'!s5'm!s51o!s51q!s51!#YB&!s6'!|M+!s6&B!s612VfjO1Q2aQ1vO1O3!s$5g026cS39!s0$80S3:Q2k!s[%n!s,%l!s,$!~d%j!vu$4g029;S3;O4S3<O3S3=g02:Eg02;SS3>Q!zO-!s%l30O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[Q2yQ30Q!ugA!sR%\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO4S3fQ2`Q!z&$<aS3gg02=oS3hg02>OS3ig02?AS3j!#kc$3kQ!s\%lQ2aQ35O1O3S3mg02@OS3n!zg$Q2zQ!~f%!xE$!s,$f4g02A_S3o!yD-1v!#A3%!|V%f0O3i241z!|-$4S3pQ1Hg02B=S3q!sM$ag02BYS3rO1g02CES3sQ!s3'eS3tQ1vf!|s$ug02DCS3v!zM$g02DaS3wg02EES3x!s;'F0S3yg02FOS3zQ3zg02FoS3{g02GOS3|Q1vg02H:S3}!tz$3O2S3~g02H]Q3~!z\$IDS40O7g02IdQ!t$&Q3{O2S41g02JFf0f2g02K8S4!#4i$hO2S43Q!#T>%2KRf0f2O2Q3hO3dg02L>!t:$bf1O3O4S44i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#Iu$8!w&+f0f0O3pB1128f!wc$lO1O1i297__arith!se$9i2:;liafast_de!t1%:S45g02L]!x#+!#?_$jQ1Gg02M=!|B$O2O2S46O2S47g02M]S48!sW'46Q1HQ3qp-0!t`$!s%'2`Q3rg02N@S49g02NlS4:!w=%OUS4;Q1vQ3?O2Q!s<$Q!s7%2~O2S4<!s:1}O2S4=Q!sd'P>S4>!s1&g!t;$KO2S4?!sU'{Q2|O1O2S4@O3!s;'|O2S4A!#4]$S4BO3g02QPS4CO2!{T$rO1O3Q!z2,R<S4D!tR$!s+3g02RZS4E!x~$f2Q!zY%3O2S4FO4f4Q!sA&!s221!sp5!sD'f4!sk&4O2O4S4G!sk;O4S4HQ!{`,S8S4I!zY,yQ!{Q$Q3{Q3w!s=9!{^&S\S4J!wG$!{d%1Q1R!vQ%KQ3~!v;$T?S4Lg02TfS4M!s\%UIS4N!w7,O!sd'7O2S4PO3S4QO4Q40O7S4RQ2GQ3zO1Q!tpVQ!t5&bO2S4SQ4L!}I$!t$&T!t$Bg02UlS4U!tDV!t9%!uK%SO2S4V!tD&!s^BVQ4LQ4K!sS&O7S4W!uuC!tn9g02VPS4X!sB7f6O6S4Y!tYBP!tY$!v]$2!zR$Z!td-[!td,!v=94T!t,A3~g02W4S4\g02W[S4]!tC$OQ10Q18O1O3!t<-^O8!s$%Q41Q44!#5:$!#5-$!#4}$!#4u$i2;4__x!#Ap$;i2<4__x!#XB$<i2=4__x4!s4$=i2>4__p!#5U$>!#3v21[Q1df3f0O2!#un$f!#4e%_!#Iz$f!{F$`!#J2'f4O2S4aQ1[f4f5O!#b6$f7!s6$!vZ$!s7$Q4aQ1gf4!#Lz%!#Cx'!s+5128!s+$;!s+$<!s+$=!s+$>f0Q20Q2qflO1Q2p!s,$!#BT,VflO1f?f@fAf^O9!#7S$!#7D$O3O6O8Q2JQ3s!#l\$4bQ4b!#F'&=Q4b!~h$X>Q1PflQ1JQ1dg02YDS4cQ37fmQ!#Dz~!#DzVk!#Dz@Q39O3Q!#Dp$!sQ$n!s,%l!s,$!#Dp$!#Hg$4Q3;O4S4dQ3[O2Q2yO2O1Q30O4g02ZNQ4bf0O2!$-;%vg02[0f0O1Q4cQ4dQ3eO2O3O2i2?2bs!yi$?O2S4eeQ!#Hc%Q3<Q3fO4S4feQ34Q35Q3=Q!#AT+!#;=$!uL$!#97$!#95&Q3u!#7K&!#5T]2UO2S4g!#5T/!}v+!sfAOQ4\!s[,!}7C!|K&2U!|I%g!|I&!{?/!#?<'f!|`$h!za/Q1gQ4c!vK$kO2S4i!s4'eO2S4jO2!vo1lO4eg02[m!vn%O2S4kO6O6g02\NS4l!sP+2`!sH$fQ3m!#Ad$meQ4mg02][S4n!sB$!s}$lQ4dO3S4o!sX'l!sa,!#FF+4pO3S4qf0O4Q!t3%lQ4dQ4qO4S4reQ4rg02^oS4s!#OO%1Dfn!#qL&GQ1HO3O2S4tQ!$5k-Z!sR6K!sR+u!$5X-S4v!sV9N!sV+wQ1OO3S4xQ3qO2S4yO2fhQ4sQ4vQ4yfg!s1$xQ3qffQ1HO4O4!#X0%!sz$!ti$!wA$7fn!~S~!~SYl!~SM!sQ$n!s,%l!#6%$!~S$l!~S0z!~S$!wM1!w8$!~=$zQ3>Q3\O1S4{!sL4w!sL-k!sD&3q!#Y8$S4|eQ4|eg02_JQ4zfnQ2`g02`XS4}!#3L$a8S4~O2S50g02bFS51!}&$~Q1GQ3[O4Q2`Q50Q!s=,KQ4{!s=6NQ3kO4Q2aQ50!v4'S52O3S53eS54Q53Q4s!u-$cQ1g!#Zg1!s%~!s%N26O1!s$}S55O1S56O1S57O2S58O2S59!v1$!#=[%!$;-&5:!vA$2sp!#~R%55!sh%;O2S5<O2S5=!s^/Q!$8_,5>Q1g!{w,!t9%?O2S5@!sY'n!sH$m!sH0AO2S5B!sH'p!sH$o!sH0CO2S5D!sH'r!sH$q!sH0EO2S5F!sH'!$4[$!|k+!sI%GO2S5H!u21!|~'O2S5I!s[$!#d0+!ut$2!v^&JO2S5KO2S5L!sh1B!sh-M!sh$B!sh22!sh%NO2S5OO2S5P!sh02Vfm!se%Q!#`/%mO1Q!sU%RO2S5S!#4t$5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\!{S$cQ58!#P]/!#<IT!#FY<!#G~93O6S5]O7S5^!#GF+T!#;|B!#E[$S5_!#E^&!#E,&0O!$%{$5`Q4`!#DL3>S5af!$7a$d!~18!$/k1L!wM%b!|&5cO!$:;%5!so$fgO3!#=,0!vdw5]!#?aA!#Pd$~!#@R%5cO2O3Q4LQ!#JH/_O1O3S5e!#JK+5f!#@iH3~Q4\!t''7O2!#O|&5g!wvI!ws+!#ev$1df0Q!vh+O2S5hQ1gf!}2'i!x,5f0Q1c!w67O4S5jQ4sQ5=Q5[!s/$:Q5<!wMy!#SCFYO2!#Dj05]!#Do,!{GK!{D1Y!{D'!{A8f0Q1ap,2spfh!zK~!zKL3~Q4LQ!y}-!yzV;!yz+!ywWf0!yo&!yl&;!#G}0!vU,\!vU8O4S5k!ya$@Q5Z!s/$>Q5?!yj~!yj<S!#Jq/!ybdg!#6$,!yb<l!#=''ff!yf:!#U[+2`Q3rQ49!#aq&>!s+$?Q4=O3!s:'@Q4AO3S5lO3Q!#a00S5m!v`+!#`&0!s63!#a#&2O2S5nO4O4!}z~~O2S5o!#]+,^O2S5p!wL'!#:o94O6S5q!wg/!#;pP!s|95O6S5r!#8MJM!s5$OQ5pO3!#8P$!}>75g!#[fD!s+$;!yX%i2@4__p!#[r$@S5s!xq0!#4S%~f1O2f!#Zn%!$$/%f!$RJ%f2O!$RB+Q1gf2Q57!}K'S5t!#Zl9>!s+$@S5uf0Q1iQ24!#BQ-!zc'affO6!}v3v!}m$BQ5YQ4sQ1nQ5A!#V7|O!#V+8!}WES5w!v`$[Q1Kf0!}J4S5xf0!#G#'p,3PV2O2!}H5Q5sQ!vB%n!vB2m!vB+e!vB5y!vB$DQ5X!vB$pQ5C!sv'wQ!tI%o!tI+HD!tI8!xx0!~+5!s+-5nf2!#j~,2!#kk0!s2'!~4~!$6r&S5zQ4LQ4P!#6T'!}k]!}PMQ!}Em!}=%!}:7!uY%!}?+!|gCf0Q1pQ28!#KM-!x`&f`fd!yH5{!yH$FQ5W!yH$rQ5E!yH'_Q!#H0+!#N-+!#H5-!$P],5|!~l&!sP+fc!#Gn~!#GnZ|!#Gn&!w};!#F{[|!#5e+!#Fn:r!v;<O4S5}!wQ$HQ5V!wQ$tQ5G!wQ3z!#R4+fb!#=`C!#=f8!#x~$0O2S5~!s:'!#xv'=Q5l!#\8%!#wx8!#v{?!#w^3!sU+Gf4!#3;+!#w//!#3#D!xNG!#=k$RO2S60!#w2,Q!~|$61!xa%!s>&LO2S62!#8%3!#CjpLQ61!#?D'Y!t6E!swG0!u&a!#?u97O6!|QJ6!|I$\!#5H=!#5LO<!s+$=!#5X<!s%%!|n$2f3!#Fb%1ZQ4af5O2Q4aQ1Zf8Q1g!#t^$4!#?v/4!#?v,!#smR!#6J+tQ2AQ2>Q2;Q1y!}3-]f^f_fbO:!}{263!}{$LQ5U!s/$IQ5K!#K+~!#K+9!#Fi%!#Qhn~!#K+B!#@5-fa!#Qm~!#QmP!#}O,!#QmUJ!#Qmb!#{G&gf1!st$!vZ90!vZ=O4S64!yc$PQ5T!s/$MQ5O!yl~!yl<z!ylt!#@m%!yqC!#@^,f`!yq~!yqS!#yV$!#^}+!yyXN!#_d+65!y|[7!y|-NO2S66!vh95!vh=O4S67!yv$SQ3q!s/$QQ5RfA!w%0!#?>:5~Q4B!#>u=H!wPD!$4XC!$2'E!$0g+65!#:,_!uc24_!#hf+3O2Q1[!#9g$!#Rz$6!s6$!~I-3!wK$!#9mR!$-\'oO1Q2p!s,$!$-\/oO1fBfDfaO8!x#1!#ze'!s$1!#n#-g02bfS68Q37fo!#zu~!#zuWm!#zuL!sQ$n!s,%l!s,$!#zu$mO1!#zu+69Q3ZO2S6:!wW$Q6:!#i\$2!#q2/68Q69Q3\O2S6;!sO&;!#c1$!sO8]O2S6<!sO&<!sx>^O2S6=!sO&=!sO>_O2S6!$|:%6>!sO>`O2S6?!sO&?!sO>aO2S6@!sO&@!sO>bO2S6A!sO&A!#;0$!sO8cO2S6B!sO&B!#4^$!sO8dO2S6C!sO&C!sO'!#~P&!s$1S6DeQ6Deg02d0Q69Q2`Q4}g02e?S6EQ1vO2S6FQ51Q!s4$Q3ZQ57O4S6GQ2`Q!s@0\Q5!xa$H!s@4]!sZ&I!s@4^!s@&J!s@4_!s@&K!s@4`!s@&L!s@4a!s@&M!s@4bQ5JO4S6N!s@4cQ5NO4S6O!s@4d!s@&PQ2aQ6FO1S6Q!{{7S6RO2S6SeQ6SQ4sQ!#<D+b!|9&o!|9%!s,$l!#3U$!|9$oO1O1S6TQ2|f0O6S6U!w{&!%<I$|O1S6VO!$<T$120S6W!t$$!t-F6T!$Im&!t#%X!t#&X!#:@%!sw'Y!swO}!sr%Z!sr&Z!sr2[!srO~!sr%\!sr&\Q!u_1]!#|[$6!}w$_O2!$-$$e^S6`!sz&f0!$\J%!#@U-bg02g<S6a!sK-S6b!t3&b!t30eQ6WeQ4sQ6YQ6_!t/%hTS6c!t|&!t/<j2S6d!sK-S6e!t/&e!v00eQ6Y!t/%[Q6^Q1vQ6c!uy&!t&9Q6d!sF-S6f!s}&f!s}3[!s}%]!#eK%6`Q6T!sy;a!sB&S6g!su&g!u}3]e!#:V,!x32g02kJS6hQ37fq!#:M~!#:MW!yk$!#:MH!zE7!#:D'i!}8%3S6j!vC&j!vC0!{@36hQ6i!|p-3S6k!s_&k!ws0!s_:}!sZ%l!sZ&l!sZG~!sZ%m!sZ&m!to1!#8++S6neQ6neg02lUQ37fp!w}~!w}Yn!w}M!sQ$n!s,%l!s,$!#69$n!#?L,Q!#7`12|Q6V!s=6!wu%Q27!sB6}!s=9~!sp%!#8G,2S6oeS6pQ6oQ4sg02mdQ1PfpQ6iQ51g02o2S6qQ2Sg030>Q!$cV$!#f''!$-v&S6rO3S6sQ2dO4S6tO4S6u!#Id%!xd%2zO2!s1$!$/|$6rO2Q2uO2!#M~a!$21,!#^%E!#f412yO2!$R0+!#M8N5`!uM&1df1!sn%!#T08!$1r%i!#Pko!$0[J!ue26r!$1c4:!uvZh!x:%f1!x8,!#hj8c!uv7!$z9-1dQ4cQ6iQ3[O2S6!w\&!yB&Q6v!t/,O2eg031JS6wQ6iQ6sO2eQ2Sp-0g032UQ!ze$Q6tO3g0332!{,'g034<!sC-S6xO4Q!sj&xO2!$s6,101eQ6u!#96$g034Y!{r+2`Q4}!sl%O2S6yQ6tQ2aQ6yO1O3S6zO4S6{eS6|Q6{g035hS6}p,2fxQ1Pg037:S6~Q3@Q2`!$gp$Q2aQ2S!sc$70Q2`Q1=Q4~O1g038KQ3e!#3Y%!s;%!sM%1Q52Q6RQ6zfrQ!#5T~!#5TPp!#5T@S72Q39!#5U%!sR$n!s,%l!s,$!#5U$p!#5U$S73Q3;Q2PQ2QfqQ2Rg039VS74Q3jQ2WO1S75!wP$~Q3>!#5T%!s4+!$g=%!s9'4{!sB-~!sP/30!s40?!s40@!s40A!s4,[!s=-C!s=,e!s=-E!sb0F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40N!s40O!s4,k!s=-Q!sK0R!s40S!s40T!s40U!s40V!s40W!s40X!s40YO!y3$!{'$3!s$aS76Q2ag03:eS77O1Q2{Q3dO1S78Q!#;-$!#O''!#Nr'!#Na'!#NP'!#N?'!#N-'!#Mu'!#Md'!#MS'6PQ!#<z4!#;C$56O1O1S79!#=/<!sB8}!s=9~!s=830!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=%!#Ul8!s$cS7:!t?$qQ6sQ2aQ6q!#:s$;!~}$}!s?$qO2O1S7<!sF'Q2`Q4}!s%'~!#Z\$7=Q6EO2S7>Q4~O2S7?Q51Q!s4$!s/$=Q6EQ51!sV%!#F-$O4Q30O4Q3eO4Q2aQ7?!tJ%@O9S7AQ4qQ42Q4}g03<1S7BQ3s!$b4$2S7C!sz$!s9+Q!sU$O4S7DO2Q1CQ7Cg03=@S7EQ1PQ!#=y$3hQ70Q71g03>GQ2P!#=M$g03?YQ1vQ72O2Q6zO5S7FQ2!$cG%8Q7DO3dQ43g03@9S7GQ16f0O1Q16f1O1Q1!$]u$6f2O1f1f0!$im&Q2hf3f2O2!s/%1O2O3S7H!#Bk$!sI,!#on$!s/$!$jR+6f3O1!sA$!%4X%S7IQ7H!sB&4O1!t$$!sB&g03@W!%KF%3f0n20!#An&12!s-%0i2A2b!#Td$Ai2B2b!$r$$Bi2C1n!s1$CS7JQ!uR47IpB112A!s+$B!s+$CS7Kf0Q1:Q2QQ1JQ2PO1S7LQ42!uG$P!wD%!uR$!sK%!uT$Q1:Q7LO2O3dO4i2D1HpB212DS7Mf4f3!u4&L!%8q-g03A;S7NQ37fs!#Ph~!#PhW!{k$!#PhH!sQ$n!s,%l!s,$!#B9$q!#i6-7Og03BFS7PQ7AO1S7Q!y`%ZQ!%[m&Q!%[h$3CPS7Rg03D^Q52g03ElO2S7SQ7QO!z'$dO3S7T!$eI%!%;;$u!z<'U!#J%,1!w&%G5S7VQ1PfrQ7OQ7AO4!%=21sQ2Qfr!%=2$7W!%=2,!$fJ$!u/$H?S7X!u/&YO2O1g03IGS7ZQ7Ofrg03JTS7[!sG&\O3!%=P%!#VF$!z>$2!%>^1!xf%t!xf~!xfYr!xfM!sQ$n!s,%l!s,$!xf%r!xf0]Q!xY0!x$2v!x$'^!x$2Q!w{%sQ7]!w{7tQ2Qfs!w{&_!w{5]Q!wn%Q7ZQ7]fsQ!w\:!%C:=uQ2Qft!t1&`!%C:-X!s=&!%By7!%rA$!%By6wf!%By67aO!%[a/!y4-v!y4~!y4Yt!y4M!sQ$n!s,%l!s,$!y4%t!y40b!y4@x!y4'c!y49uQ7b!y47vQ2Qfu!x%&d!y45b!y4/bfu!y45!wK,w!wK~!wKYu!wKM!sQ$n!s,%l!s,$!wK%u!wK0eQ7Qf1!wK51D!#=n$Q1Dfy!wQ'f!wQ9vQ7e!wQ7wQ2Qfv!wQ&g!s=+1!wQ'e!wQ/efv!wQ3!}W>yQ2Qfx!t%&h!}W1x!}W=w!}W<{!}W9i!}W0!y+%y!y+~!y+Yw!y+M!sQ$n!s,%l!s,$!y+%w!y+0jQ7Qf3!y+86!y+'|!y+'k!y+9yQ37fz!vJ~!vJYx!vJM!sQ$n!s,%l!s,$!vJ%x!vJ0l!{a7zQ2Qfy!z^&m!s=+4!{a'l!{a/lfy!{a4!w?57!w?'}!w?'n!w?9zQ37f{!w?~!w?Yy!w?M!sQ$n!s,%l!s,$!w?%y!w?0o!w?7{Q2Qfz!w?&p!s=+5!w?'o!w?/ofz!w?1!#3x=}Q2Qf|!t#&q!#3x0|!#3x<{!#3x:p+01@f1O2S7r!#3~4s!#3~/!xx29!xx$7rO3S7t!xr9}Q37f~!xr~!xrY|!xrM!sQ$n!s,%l!s,$!xr%|!xr0u!xr7~Q2Qf}!wq&v!s=+8!xr'u!xr/uf}!xr2!vc+~Q37!wm$!vf~!vfY}!vfM!sQ$n!s,%l!s,$!vf%}!vf0w!vf6!uq%2Qf~!vi&x!vi+9!vi'w!vi/wf~!vi/!|[=p+01BQ2Qp+01A!t'&y!|a0!s@,!|d7!th$!|g?D!#=d8z!#=d0VQ1P!t7%!xV%B!xV~!xVX!u^&!xYJ!sT+n!s0+l!s0'!xb$!vU,!xe'{!xe:C!wc&B!wc&|!wc+<!%=f'!sN%!vP~!vP[A!vPPA!vP+A!vP+A!vP/A!vP0}!{W/}!vB%!{Z0!vi3D!vi&C!vi&~!vi+=!{3$WO1S80!sH,O3S81f0!$3L%!su%!s[3!wF+D!wF~!wF\B!wFPB!wF+B!wF+B!wF/B!wF/82Q75!wF'82!vU&aQ77O1O3S8!wN=E!wN&D!wN%84!vq+>Q!wF%!s@%!#3<&ef0O1Q81Q7JQ!#aL'XQ80!#aD&W!#aD2X!#aD'80!#aD%!#a?$!#=P&E!sM$WQ!&VI%:!sj$dO3S85Q80O3Q3oQ1;Q8!&2C$!u73G!u7&!&<Y$S86!u7+@f0!s?,O3i2E1b!yV$ES87f1Q2Xf0O6!sx5F!sx&E!sx&8!sx+?!#7%%!s@%O3g03K]S89!#7v=H!ss&G!ss&:!#7v3G!#7v?FO1O1S8;!#7y:Jf1O2S8<!#7|38=!#7|&f@Q4s!th&!v=/!tN&!&@27@Q2\O2!tU,E!tU%>!tU21DfB!#HN%p+01I!#9V78?f0g03L7!t&+!%Md$2[!xa'5Q2[!xa&@Q2^eS8AO2S8B!~30G!~3~!~3\E!~3PE!~3+E!~3+E!~3/E!~3-g03LUQ76Q8AO2!~:$8>f<Q8AO1!|z$;Q8>O2O6!wQ&8BQ!we$!%Rr-A!x4$S8CQ!yW41DfC!x$$!yQ3!||';!sL$CQ1;!#[k$!uf%G!#?E$!|U%!tU';O2Q8C!|[%^Q2ef;f1g03M_f1Q2cQ2cQ43f0O5O2i2F2Hr!sd$F!s+$1O4i2G3A10!~r$GS8DO4O4i2H3Hms!s:$!#mM%i2I4__rc!s4$I!sc$Hi2J4Hinv!s4$J!&<<$n211100001012!s/$0!#9+$Di2K3Hf!tL%K!sSEL2H!&Fs$L!sRC!|u&!sL&0!sL-!#qD$i2M1e!u-$Mi2N4Hsok!s4$Ni2O3Hfb!s3$Oi2P3Hv!s3%Pi2Q5Hpin!uy%Qi2R4Hsc!vC%Ri2S3Hs!v$%S!#D}5!&&,0X!&%l+!&%&-ei2T2H!x8%T!#r_$gQ!&%6$!&'A$!%_'+!%z7%Q3gQ2dQ3iQ!%ys&8E!#v2'3S8FQ!%yn?Q!%yi/3pQ45Q47Q!%tJ4!sL$!%0zp!$dz%g!$dr&8G!$a\C!%nx,^!$aZDQ1vQ1gf0!%a?$8HQ!%i2-2O2!%4l$!%he7!%`@0f@!$<L1!%gz$4eeQ!%c`/!wA,!vS_!u~-!$iAFO!$?EIQ1vQ8HQ1[f!&6s$!ub/Q!%bo2[Q4jQ4i!%bY18EO4eQ!%bL$Q!%bG68FO3O4S8IeQ8IQ!%bB$!%b5'8EQ4pO3S8J!%az28JO4S8KeQ8KQ!%ZU'59Q5\Q!%J0-!%CP-!%8d-!%5T-!%/>-!%&w-!$x--!$qL-!$jW>!x,d!$m+D!w[&!$lc0!z8%oO1f5O!%7N/!$gV<!$_{%Q!$\C%!$K4$6|Q6{Q!$A\+Q!$AW-2dQ!$AW+8LQ!$A30!$?9$!$>k2Q!$>f%YO1S8MQ76!#FM&Q78Q7:Q7;Q!$,r,7@O9S8NQ8JQ42Q!$+W3!s@$O4S8O!$+W&Q!$+R1!td%!$+2/8O!$+2$Q!$$><Q7NQ7OQ7PQ8NO1S8P!#}W7Q7RQ7SQ8P!#}C+8QQ!#}/3Q!#}&,8N!#Q5'!#|n7Q7X!tA&R!#N4'OfrQ7[!s=&SO!#|_H7]Q!u+08QQ!#yn?!tg/!#yZ7!t_-]fsQ!tW:!#:S5!#yF0Z!#yF+!#x\:7b!u15!#uk>!u1/!#uW7!u1-bfu!u15!tF'eQ8P!#rz,8QQ!#r`?!tF/!#rL7!tF-efv!tF3!vI7!#r8/Z!#r8+!#qN47jQ8P!#nq,8QQ!#nW<7l!t{0!#kf7!t{-lfy!t{4!t4,!#kL;7o!t40!#h[7!t4-ofz!t41!v/7!#hG/Z!#hG+!#gW48QQ!#gC<7u!ti0!#dR7!ti-uf}!ti2!#dR,7w!sr0!#a[7!sr-wf~!sr/!u[7!#aA/Zp!#aA-!#`Q<7{!tU0!#]H47}!tU/!#ZY%!tX0!s`%!#Z?2YO1S8Tp!#Z?/U!#Z?D82Q8M!#L<$!t02!#Vy0!t$$!#Vy7U!#Vy/ZQ8T!#Vy&Y!#Vy2Z!#Vy+T!#Vy=Y!#Vy,Y!#Q>%VQ8T!#Vy+TQ!#V0$Z!#V0,!#Un0!wV$!#Un&Q!#Ui4!#UO0!sT$!#UO'!#TYF!sX$!#TY'8?f0Q!#MA$!uG$!#M:%!s+$!#M2%!s+$J!#L%GK!sLH!#Luc!tl$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#LBDZ!#LB9!s/$Tf0O1n200212E!tR%2!t[$!s'$i2U2b!tZ%U!s+$Ei2V4C18!s:%Vi2W5Vwr!&Bs%Wi2X3Vti!s3$Xi2Y6Vinlen!s6$Yi2Z3Va!sC%Zi2[3Vn!s3%[i2\3Vhw!s3$\i2]3Vi!#Fu$]i2^3V!#R9%^i2_3Vsl!s3$_i2`5Vlo!#P'%`i2a4V!#Oh&ai2b7Vhshif!&DM$bi2c6Vhmas!sU%ci2d3Vh!sq%di2e3Vh!sa%ei2f6Vw!sP+fi2g3Vp!sP%gi2h4Vwsz!s4$hi2i3Vw!sA%ii2j3Vw!sk%ji2k2MS!s2$ki2l3MS!vN%li2m3_H!xq%mi2n3Hg!#Si$n!yF+0!yF9i2o2_!zf%o!yL7!sR1p2H!&Jn$p!zF?!~;$!#zL<E!~Q'P!~Q-P!~Q$Q1;ef!#3w$!z$/!&o=0CO1O2Q85Q1;eQ8VQ1;e!$bP0!sh&!#_410Q8@!#_4&!sj$!#qX%!#DR,!&wh$8@Q2b!#;'$!ta$!#`z+fG!#_B6!#T}/q4Lil!uz%qi2r4Lai!s4%ri2s4Ln!s4&si2t3L!y3&ti2u3L!xS&ui2v3LI!}S%vi2w5Lstrm!s5$wi2x3LH!#3i$xi2y3LPV!s3$yi2z2LW!s2$zi2{2L!y=%{i2|3Ls!|V%|i2}3O2!$Jb$}i2~!u1'~i302O8pB0130i312HW!s2$1i322HK!s2$2i333HRI!s3$3i341s!s1$4i351m!s1$5i364reg!s?%6o").
Qed.

(** + 0x15c (1.4; after the first fill_window): a0 = lookahead; < 3 goes to the final stores, else s6 = 2 *)
Lemma first_check : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s -> getr regs 8 = zw S -> getr regs 2 = zw sp ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x15c)) : word) m s6p_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word)
                       else ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word)) m s6p_rom)
    /\ getr R 10 = zw (ds_lookahead s)
    /\ (3 <= ds_lookahead s -> getr R 22 = zw 2)
    /\ (forall r : reg, reg_in r [10; 11; 22]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  ltac2:(KReplay.run1z (kr_t_SetDict6pC ()) [] "#'T8p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR$O1S17!s,%8O1S19O1S1:O1S1;O2S1<Q1;g003LS1=Q!sp&!sU&>O1S1?pB1!td%3ng005TS1@p,3memp,1Sp,2spp,1pp,2zpp,2dsp,3ROMf1f0O9g006e!s<$f1O2g0085g009SS1A!s<$O1g00;3S1B!s5&f2O3g00<VS1C!tg%=0S1Df5g00>7S1EQ!uk$>ZS1F!tv$S1Gg00?8S1Hg00?TS1IQ15Q1GO2dO3!tB$@7S1Jp,1SO1O3Q!s~$Q1Df6Q!st$Q1F!vJ,S1KQ1HQ!sj&K!sj&Q1J!u^$O1!tk$AAg00BNS1L!sb'!s%%1!s+1!s%2!sM/!t:&MO1S1NO1S1O!wo%!wu'P!s5/!s9%Q!t:7!s/%PO1S1R!sW3S!tk:!sO4T!sO1!tY+S1U!xVCHFWO<g00C[S1Vg00D6S1WQ1U!vL%2S1XQ1W!s3$g00DRS1YQ1K!t=$!v;2!v/&Z!tH'[O1O2S1\O2S1]!x3$DoQ1LQ1QQ1SQ1TQ!tjJQ1VQ1Wg00F;S1^!xr$2S1_!s:&YS1`p,1Sg00G6S1aO2S1bQ1\O2!tA$HD!tAZg00IPS1cQ1^g00IlS1dp,1p!uJ%eQ1WQ1`Q!s:'g00K:S1f!v8$!{|'O2S1gO2!tZ$S1h!t]$KW!ux]!tX%LdS1i!tX,j!tX'!s:&Q!tA+!t>$N0!t>cO=S1k!t>,l!t>'!s:&Q!uk&!~Z'O2!tM/PI!tMcQXS1m!tM,n!tM'm!w?+Rd!t@/T2!t@cU?S1o!sI$!tA%pQ1c!tA$!s;'g00VJS1qg00WbS1rg00X@S1sg00Y_S1t!v$'!sd$u!xo+v!tn$[=!y7,!vT,!s,$g00\Z!u4WS1wO4!u9'!~e/9!}?%xO1S1yO1S1z!z\1{!sX$!t],!sb/!s%+y!#3n-|O1S1}O1S1~O2S20!uJ$]g!uJ<Q!ti23!sH/O2S21!s@$B!tQ2}O1S22O1S23O2S24!t5$_DS25!t8C!x3&``S26Q!wR-S27!sk$bAS28!t}I^g00c]S29!sn1:O2Q1cQ2:Q!#5`+8O1S2;O2S2<O2S2=!t9$e?S2>!t~F`Q27Q!s}%uO2f@Q!#=2HBfAO9!#4W$f^S2?!yP/fC!sb%!s]&fB!sP'giS2@g00i6!t'3dsO4S2A!tH%fCO3!u}$;g00jFS2BQ1CQ1?!sD&0!{k$j_S2CQ1>O1S2DO3O1S2EQ!sP'fEf1O1Q!s?%!#?d$i201xpB1120!u9&C!#36$g00kAS2FQ1<!s%$Vg00k[S2GQ1Lg00ldS2Hp,2fxfFQ1EQ1:!zh-!#<2-1!s;1!s8+ZO1S2I!{'+2J!s1,KO!#<5-2LQ1HO3S2MfEg00mkS2NO5Q!tL'0g00o<S2O!v6%o\S2P!#;O&!#;C$2Qg0109S2RfDO1O2!t}:1Q!tG3S!tG&T!uW=!s%+1Q!u8,!sl1U!sl&Vn010!s#$20000fEQ2NO5!xA&!#Aq&0!#Aq04!si%W!si&XO2S2YQ1JQ!uB&1!se&WQ2QQ!uV,!st'1!st11!sw$S2!wA$[O1S2\!t#&]O2Q1JQ1KO1S2^O3S2_!y5%Q16Q15O1S2`Q1CQ2Og011\S2af0g012iS2bQ2`Q2XQ!s/%!t>+!t3%c!t-&d!sE&2]g013IS2eQ2`O1S2fO3O3O3S2gO2g013iS2hO3S2i!u;,2f1O2S2jQ1DfHf1O2O3!zy'11r!zy$!zo$O2i221RpB0122O2f0Q!}52E!}51D!}5$Q2@Q!|o+F!|o'Q!|C/H!|C4!|>0F!#<N&!sr1G!sr8I!srAG!x-$!}'-Q!|~$!{S+JQ2MfIQ!{g1Q!{b$Q2P!xs&H!sk%TQ!z14I!z14!yd+H!yd6!so&!xy'2`Q!w^+!wU%L!wU/!wP/!wK/!v2-I!v28L!v2AJ!{:%!s]4M!s]AKO1!vg>NQ2MfM!vgBL!vg<M!vg=L!vg6L!vgCP!vgF!uu2O!uuANO1g014!#CqWg015XS2k!sS,Q1aO3!}F$VQ1W!#IP$16bS2lQ1:f0O2S2m!#<p%mQ1bO2O2f4f1f2f1f0!}Q%32Hx!uD$3!s+$0Q2kQ1;fQf0O1!s8%!t7+S2neQ2ng017L!#=A6fPfMO4!u~$rQ1AfPO1!#Ay,3g018h!s^8QfN!s^,qQ1rg01:DS2ofQ!y{%g!sd$;d!sd8RfO!sd'g01=AfR!#IP$3g01>f!sY8SfP!t?4@BS2pfS!t?%!u+0A`!sk8TfQ!tF-C?fT!xJ$D_S2q!#DW13O!y^$g01E<!sr8UfR!t_,BfU!#D$/3g01FX!s^8VfS!u?4H4S2rfV!u?%!sk0IR!sk8WfT!u?-K1fWO1Q2q!#E@1!u:,LT!sm8XfU!#D>/1N4S2sfX!tW%cQ!s2%Q2;!#@U$1O!uI9YfV!sm1Q5S2tfY!sm%WQ!s2%g01RUS2u!s>%!sv$T7!sv8ZfW!#Fj&Q2RfZO1!sT$UU!sT8[fX!#E@+uf[O1Q2Rf[!zE'2g01W1!s`8\fY!u-1XMS2vf\!uu+!s2$Q2<!t}&Z2!sm8]fZ!sm1[NS2wf]!sm+!s2$!sm,\m!sm8^f[!sm1^IS2xf^!sm+!s2$!#Hd,9O1O2S2yO2O2Q!#JY8f_f\!vi,6Q1tf_O1!#6B$!#JE7f`f]!tT-Q29Q1tf`!#As$z!tW&z!uB&Q!#Iv8faf^!wX,!tC$aO1O1!ss&a!tO&!{c$Q1s!s:-!v=$_!v=9bf_!v=1aIQ1tfb!ti%{!ti&{Q!v-%g01bk!sn8cf`!sn1dIS2|fc!zk+!s2$Q1K!sm&eg!#A1/e!#A1&fdg01g:g01gU!sH;O8Q1Vg01hfQ1L!s?$pfd!tL$g01j7!s;6kF!s;6lU!s;$!#Ul'!#9^%1SQ1tfdO1O6g01m!t2'2zp!s>'4!#;A$O2fOO3O9g01o5!sq&`!sf%!#HV,2[!#H8+}O2S2~g020=S30Q!s%'g020\S3!sK%32O1S33O1S34Q2R!t?$5g021;!#=B%e!}n%21]S35!#=Y+e!{7+!s2$Q2QO2!#>h+!sD$O3!s7,f!zl%OQ!sj/g!sj-g!sj+!#@2;lQ2MfkQ2NO5S36!#@52f!#@$8k!#@$<j!#@$5jO!#@$An!#@$8S37!#@',1!sw,h!v]&2AS38g022bS39g0240S3:Q1Lfjg025<S3;fkg026FS3<Q1rQ2bQ1r!xL$!s0&2sp!s1%!#`^'!s5'i!s51k!s51m!s51!#[f&!s6'!|j+!s6&B!s612RfiO1Q2eQ1rO1!#Kc$!s$1g026cS3=!s0$80S3>Q2o!s[%r!s,%p!s,$!#3%$i!w:$4g029;S3?O4S3@O3S3Ag02:Eg02;SS3BQ!zl-!s%m4O1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_Q2}Q34Q!ugB!sR$`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO4S3jQ2bQ!z&$<aS3kQ2hg02>OS3lQ3ig02?AS3mQ2!uA$nO4S3oQ2eQ39O1O3S3pg02@OS3q!zb$Q2~Q!~~%!x@$!s,$f4g02A_S3r!y?-1r!#AK%!|Z%f0O3i241z!|%$4S3sQ1Hg02B=S3t!sM$eg02BYS3uO1g02CES3vQ!s3'eS3wQ1rf1O2S3xg02DCS3y!zH$g02DaS3zg02EES3{!s;'F0S3|g02FOS3}Q3}g02FoS3~g02GOS40Q1rg02H:S4!tz%3O2S42g02H]Q42!zW$IDS43O7g02IdQ!t$&Q3~O2S44g02JFf0f2g02K8S45Q2Og02=oS46O2S47Q!#Uk%2KRf0f2O2Q46O3dg02L>!t?$^f1O3O4S48i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#J:$8!w/+f0f0O3pB1128f0Q2RfkO1O1i297__arith!se$9i2:;liafast_de!t1%:S49g02L]!x++!#?|$fQ1Gg02M=!|B$O2O2S4:O2S4;g02M]S4<!sW'4:Q1HQ3tp-0!t`$!s%'2bQ3ug02N@S4=g02NlS4>!wB%OUS4?Q1rQ3CO2Q!s<$Q!s7&!wS$@!s:1!tK$AQ!sd'P>S4B!s1&g!t;$KO2S4C!sU'0Q31O1O2S4DO3!s;'!s6$E!#YP%4FO3g02QPS4GO2!{Y$uO1O3Q!z7,R<S4H!tR$!s+3g02RZS4I!y'$f2Q!z^%!u-$JO4f4Q!sA&!s221!sp5!sD'f4!sk&4O2O4S4K!sk;O4S4LQ!{e,S8S4M!z^,|Q!{V$Q3~Q3z!s=8!{c'S\S4N!tP$!{i%1Q1N!vQ%OQ42!v;$T?S4Pg02TfS4Q!s\%UIS4R!w7,S!sd'7O2S4TO3S4UO4Q43O7S4VQ2CQ3}O1Q!tpVQ!t5&^O2S4WQ4P!}N$!t$&X!t$Bg02UlS4Y!tDV!t9%!uK%OO2S4Z!tD&!s^BZ!s^$O!sS&O7S4[!uuC!tn9g02VPS4\!sB7f6O6S4]!tYBT!tY$!v]%~O2S4^!td-_!td,!v=94X!t,B2g02W4S4`g02W[S4a!s<$SQ10Q18O1O3!t<-bO8!s$%Q44Q48!#5:$!#5-$!#4}$!#4u$i2;4__x!#Ap$;i2<4__x!#X_$<i2=4__x4!s4$=i2>4__p!#5U$>!#3v21WQ1`f3f0O2!#x:$f!#4e%c!#J?$f!{F$d!#JO'f4O2S4eQ1Wf4f5O!#c5$f7!s6$!vZ$!s7$Q4eQ1cf4!#M?%!#Cz'!s+5128!s+$;!s+$<!s+$=!s+$>f0Q1{Q2ufkO1Q2t!s,$!#BT,RfkO1f?f@fAf^O9!#7S$!#7D$O3O6O8Q2FQ3v!#o$$4fQ4f!#FH&=Q4f!~h$X>Q1LfkQ1JQ1`g02YDS4gQ3;flQ!#Dz~!#DzVj!#Dz@Q3=O3Q!#Dp$!sQ$r!s,%p!s,$!#Dp$!#I+$4Q3?O4S4hQ3_O2Q2}O2O1Q34O4g02ZNQ4ff0O2!$0S%rg02[0f0O1Q4gQ4hQ3iO2O3O2i2?2bs!yi$?O2S4ieQ!#Hc%Q3@Q3jO4S4jeQ38Q39Q3AQ!#AY+f0Q1WQ4g!sN$nO2S4k!s4'iO2S4lO2!sr1oO4eg02[m!sq%O2S4mO6O6g02\NS4n!sP+2b!sH$jQ3p!#>g$oeQ4og02][S4p!sB$!s}$kQ4hO3S4q!sX'o!sa,!#CN+4rO3S4sf0O4Q!t3%kQ4hQ4sO4S4teQ4tg02^oS4u!#LT%1Dfm!#nt&GQ1HO3O2S4vQ!$4F-V!sR6K!sR+w!$43-S4xQ3tO2fgQ4uQ!s3$ffQ1HO4!#Tm%!so$!t-$!v^$;fm!zs~!zsYk!zsM!sQ$r!s,%p!~I%!zs$k!zs0y!zs$!vj1!vU$!z]$yQ3BQ3`O1S4z!sL&3t!#4|${eQ4{eg02_JQ4yfmQ2bg02`XS4|!{L%a8S4}O2S4~g02bFS5!#7`$}Q1GQ3_O4Q2bQ4~Q!s=,KQ4zO4Q2eQ4~!uU%S51O3S52eS53Q52Q4u!ts$_Q1c!#Vk1!s%~!s%N22!#X?&!s$wS54O1S55O1S56O2S57O2S58!v1$!#9B%!$99&59!vA$2sp!#|]%5!#zL$5:O2S5;O2S5<!s^/Q!$6j,5=Q1c!{>,!t9%>O2S5?!sY'j!sH$i!sH0@O2S5A!sH'l!sH$k!sH0BO2S5C!sH'n!sH$m!sH0DO2S5E!sH'!$2f$!|2+!sI%FO2S5G!u21!|E'O2S5H!s[$!#`4+!$#S$|!ut%IO2S5JO2S5K!sh1B!sh-L!sh$B!sh2}!sh%MO2S5NO2S5O!sh02Rfl!se%P!#\3%lO1Q!sU%QO2S5R!|G$S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[!{S$_Q57!#LD/!#JA%!#J?&Q3x!#HU&!#CgPQ4XQ!#Ce93O6S5\O7S5]!#C,+X!#AtB!#AB$S5^!#AE&!#@l&0O!#~c$5_Q4d!#@33>S5`!#:^$!#av3!s%%!$DM02Z!wM%a!|&5bO!$8F%5!~z$fgO3!#@O-!vdy5\!#E~A!#LK$2!#G0%5bO2O3Q4PQ!#F//[O1O3S5d!#F2+5e!wA+!#G-AQ4`!t''6O!#Kc'5f!wvI!ws+!#a]$1`f0Q!vh+O2S5gQ1cf!}2'h!x,5f0Q1_!w67O4S5iQ4uQ5<Q5Z!s/$9Q5;!wMy!#O&FUO2!#O#/Q5\O7!{GT!{D1U!{D'!{A8f0Q1]p,2spfh!zK~!zKM!uw$!y}-!yzV:!yz+!ywWf0!yo&!yl&:!#L7,!vU0X!vU8O4S5j!ya$?Q5Y!s/$=Q5>!yj~!yj<W!v2$!yblc!#6$,!yb<h!#=''ff!yf:!#QB+2bQ3uQ4=!#]X&B!s+$CQ4AO3!s:'DQ4EO3S5kO3Q!#\o0S5l!v`+!#[i0!s63!#\f&2O2S5mO4O4!}z~zO2S5n!#Xk,ZO2S5o!wL'!#:o94O6S5p!wg/!#;pP!s|95O6S5q!#8MJQ!s/$SQ5oO3!#8P$!}>75f!#WMD!#WE$!yX%i2@4__p!#WY$@S5r!xq0!#4S%zf1O2f!#VU%!#|3%f!$PU%f2O!$PM+Q1cf2Q56!}K'S5s!#VS9>!s+$@S5tf0Q1eQ20!#BQ-!zc'affO6!}v3u!}m$AQ5XQ4uQ1jQ5@!z|%Q!}sX!wEAS!#8@0!}WMS5v!v`$WQ1Kf0!}J4S5wf0!#G#'p,3PV2O2!}H5Q5rQ!vB%j!vB2i!vB+e!vB5x!vB$CQ5W!vB$lQ5B!sv'vQ!tI%k!tI+HD!tI8!xx0!~+5!s+-5mf2!#fe,2!#gR0!s2'!~4~!$2v&S5y!wv$T!#6T'!}k]!}PMU!}Em!}=%!}:7!uY%!}?+!|gCf0Q1lQ24!#KM-!x`&f`fd!yH5z!yH$EQ5V!yH$nQ5D!yH'^Q!#H0+!#N-+!#H5-!$Nh,5{!~l&!sP+fc!#Gn~!#GnZ{!#Gn&!w};!#F{[{!#5e+!#Fn:n!v;<O4S5|!wQ$GQ5U!wQ$pQ5F!wQ3v!#R4+fb!#=`C!#=f8!#sT$4O2S5}!s:'!#t]'AQ5k!#[W%!#s_8!#rb?!#sE3!sU+Kf4!#3;+!#rn/!#3#D!xNG!#=k$NO2S5~!#rq,M!~|$60!#MQ%!s>$2ZO2S61!#8%3!#CjpPQ60!#?D']!t6E!swF5~!u&a!#?u97O6!|QJ61O3Q4`!#5H=!#5LO<!s+$=!#5X<!#o{,2f3!#Fb%1VQ4ef5O2Q4eQ1Vf8Q1c!#pE$4!#?v/4!#?v,!#oTR!#6J+pQ2=Q2:Q27Q1u!}3-]f^f_fbO:!}{262!}{$KQ5T!s/$HQ5J!#K+~!#K+9!#Fi%!#Qhnz!#K+B!#@5-fa!#Qm~!#QmP!#y6,!#QmUI!#Qmc~!#Qm,I!#Qm:{!vZ=O4S63!yc$OQ5S!s/$LQ5N!yl~!yl<y!ylt!#@m%!yqC!#@^,f`!yq~!yqS!y:$23!y:,!yyWM!#_d+64!y|Z!tR$!y|'MO2S65!vh91!vh=O4S66!yv$RQ3t!s/$PQ5QfA!w%0!#?>:5}Q4F!#>u=L!wPD!$0?C!$,jE!$+N+64!#:,_!uc24c!#hf+3O2Q1W!#9g$!#Rz$6!s6$!~I-3!wK$!#9mRf!$&C&nO1Q2t!s,$!$&C/nO1fBfDfaO8!x#1!#z&%!s$3!#n#-g02bfS67Q3;fn!#z<~!#z<Wl!#z<L!sQ$r!s,%p!s,$!#z<$lO1!#z<+68Q3^O2S69!wW$Q69!#i\$2!#q2/67Q68Q3`O2S6!$xz%6:!#c1$!sO8aO2S6;!sO&;!sx>bO2S6<!sO&<!sO>cO2S6=!sO&=!sO>dO2S6>!sO&>!sO>eO2S6?!sO&?!sO>fO2S6@!sO&@!#;0$!sO8gO2S6A!sO&A!#4^$!sO8hO2S6B!sO&B!sO'!#~5$!s$3S6CeQ6Ceg02d0Q68Q2bQ4|g02e?S6DQ1rO2S6EQ50Q!s4$Q3^Q56O4S6FQ2bQ!s@0`Q5:O4S6G!s@4a!sZ&H!s@4b!s@&I!s@4c!s@&J!s@4d!s@&K!s@4e!s@&L!s@4fQ5IO4S6M!s@4gQ5MO4S6N!s@4h!s@&OQ2eQ6EO1S6P!{{7S6QO2S6ReQ6RQ4uQ!#<D+^!|9&n!|9%!s,$p!#3U$!|9$nO1O1S6SQ31f0O6S6T!w{&!%9R$xO1S6UO!$8;$120S6!xZ%!t-F6S!$ET&!t#%W!t#&W!#:@%!sw'X!swO2!sr%Y!sr&Y!sr2Z!srO3!sr%[!sr&[Q!u_1\!#|[$6]O2S6^O2!$,g$e^S6_!sz&f0!$X1%!#@U-^g02g<S6`!sK-S6a!t3&a!t30eQ6VeQ4uQ6XQ6^!t/%hTS6b!t|&!t/<j2S6c!sK-S6d!t/&d!v00eQ6X!t/%ZQ6]Q1rQ6b!uy&!t&9Q6c!sF-S6e!s}&e!s}3Z!s}%\!#eK%6_Q6S!sy;`!sB&S6f!su&f!u}3\e!#:V,!x32g02kJS6gQ3;fp!#:M~!#:MW!yk$!#:MH!zE7!#:D'h!}8%3S6i!vC&i!vC0!{@36gQ6h!|p-3S6j!s_&j!ws0!s_:2!sZ%k!sZ&k!sZG3!sZ%l!sZ&l!to1!#8++S6meQ6meg02lUQ3;fo!w}~!w}Ym!w}M!sQ$r!s,%p!s,$!#69$m!#?L,Q!#7`21Q6U!s=6!wu%Q23!sB62!s=93!sp%!#8G,2S6neS6oQ6nQ4ug02mdQ1LfoQ6hQ50g02o2S6pQ2Og030>Q!$_=$!#f''!$-v&S6qO3S6rQ2hO4S6sO4S6t!#Id%!xd%2~O2!s1$!$/|$6qO2Q2yO2!#M~a!$21,!#^%E!#f412}O2!$Mo+!#M8N5_!uM&1`f1!sn%!#T08!$1r%i!#Pko!$0[K!ue16q!$1c4:!uvZg!x:%f1!x8,!#W$8_!uv7!$v=-1`Q4!~p%_O2S6u!vl&!t-%Q6u!t/,O2eg031JS6vQ6hQ6rO2eQ2Op-0g032UQ!ze$Q6sO3g0332!{,'g034<!sC-S6wO4Q!sj&wO2!$o:,101eQ6t!#96$g034Y!{r+2bQ4|!sl%O2S6xQ6sQ2eQ6xO1O3S6yO4S6zeS6{Q6zg035hS6|p,2fxQ1Lg037:S6}Q3FQ2bQ2OQ2hQ!u2$!sc%~Q2bQ1=Q4}O1g038KQ3!$m-&!s;%!sM$70Q51Q6QQ6yfqQ!#5T~!#5TPo!#5T@S71Q3=!#5U%!sR$r!s,%p!s,$!#5U$o!#5U$S72Q3?Q2LQ2MfpQ2Ng039VS73Q3mQ2SO1S7!$H4$}Q3B!#5T%!s4+!$b|%1S75!s<&4z!sE-3O1S76!s7-4O1S77!s7-CO1S78!s7-DO1S79!s7-EO1S7:!s7'_!s@-GO1S7;!s7'i!s/'n!sI-JO1S7<!s7-KO1S7=!s7-LO1S7>!s7-MO1S7?!s7-NO1S7@!s7-OO1S7A!s7-PO1S7B!s7-QO1S7C!s7-RO1S7D!s7-!vv$E!s7'mQ1K!vv0U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]!yf%!{^$!yd6F!s;5!s$?S7GQ2eg03:eS7HO1!y>$hO1S7!#Nb&!#Oa'!#OP'!#O?'!#O-'!#Nu'!#Nd'!#NS'!#NB'!#N1'6OQ!#=X4!#;y$55!z`%J!#=e<!sB82!s=93!s=94!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=%!#VJ8!s$cS7!|~%pQ6rQ2eQ6!$^6$7LQ2e!#<~%6pO2O1S7M!sF'Q2bQ4|!s%'}!#[:$7NQ6DO2S7OQ4}O2S7PQ50Q!s4$!s/$NQ6DQ50!sV%!#Fd$O4Q34O4Q3iO4Q2eQ7P!tJ%QO9S7RQ4sQ45Q4|g03<1S7SQ3v!$aN$2S7T!sz$!s9+Q!sU$O4S7UO2Q1CQ7Tg03=@S7VQ1LQ!#>W$46Q6~Q70g03>GQ2L!#>'$g03?YQ1rQ71O2Q6yO5S7WQ2!$ba%8Q7UO3dQ47g03@9S7XQ16f0O1Q16f1O1Q1!$^@$6f2O1f1f0!$f2&Q2lf3f2O2!s/%1O2O3S7Y!#CI$!sI,!#pL$!s/$!$fo+6f3O1!sA$!%0w%S7ZQ7Y!sB&4O1!t$$!sB&g03@W!%H$%3f0n20!#BL&12!s-%0i2A2b!#UB$Ai2B2b!$nE$Bi2C1n!s1$CS7[Q!uR47ZpB112A!s+$B!s+$CS7\f0Q1:Q2MQ1JQ2LO1S7]Q45!uG$L!wD%!uR$!sK%!uT$Q1:Q7]O2O3dO4i2D1HpB212DS7^f4f3!u4&L!%5S-g03A;S7_Q3;fr!#QF~!#QFW!sS$!#QFH!sQ$r!s,%p!s,$!#Bo$p!#il-7`g03BFS7aQ7RO1S7b!y`%VQ!%Y_&Q!%YZ$3CPS7cg03D^Q51g03ElO2S7dQ7bO!z'$hO3S7eQ!%7Z-t!z<'f!#J_,1!w&%G5S7gQ1LfqQ7`Q7RO4!%9l1rQ2Mfq!%9l$7h!%9l,!$fm$!u/$H?S7i!u/&jO2O1g03IGS7kQ7`fqg03JTS7l!sG&mO3!%:2%O!%R1/!%;@/!xf%s!xf~!xfYq!xfM!sQ$r!s,%p!s,$!xf%q!xf0nQ!xY0!x$2u!x$'o!x$2Q!w{%rQ7n!w{7sQ2Mfr!w{&p!w{5nQ!wn%Q7kQ7nfrQ!w\:!%?t=tQ2Mfs!t1&q!%?t-T!s=&!%?[7r!#N%$!#QS%!%>b$r!%?[Bv!%?[97rO!%X`/!yQ-u!yQ~!yQYs!yQM!sQ$r!s,%p!s,$!yQ%s!yQ0s!yQ@w!yQ't!yQ9tQ7s!yQ7uQ2Mft!xF&u!yQ5s!yQ/sft!yQ5!wK,v!wK~!wKYt!wKM!sQ$r!s,%p!s,$!wK%t!wK0vQ7bf1!wK51D!#>3$Q1Dfx!wQ'w!wQ9uQ7v!wQ7vQ2Mfu!wQ&x!s=+1!wQ'v!wQ/vfu!wQ3!}t>xQ2Mfw!t%&y!}t1w!}t=v!}t6v!}tCz!}t;z!}t0!yI%x!yI~!yIYv!yIM!sQ$r!s,%p!s,$!yI%v!yI0{Q7bf3!yI86!yI'{!yI'|!yI9xQ3;fy!vJ~!vJYw!vJM!sQ$r!s,%p!s,$!vJ%w!vJ0}!{~7yQ2Mfx!z{&~!s=+4!{~'}!{~/}fx!{~4!w?57!w?'|!w?&80!w?9yQ3;fz!w?~!w?Yx!w?M!sQ$r!s,%p!s,$!w?%x!w?/81!w?7zQ2Mfy!w?%82!s=+5!w?&81!w?-81fy!w?1!#4==|Q2Mf{!t#&3!#4=0{!#4=<z!#4=5z!#4=B~f1O2S84!#4@585!#4@/!y:29!y:$84O3S86!y49|Q3;f}!y4~!y4Y{!y4M!sQ$r!s,%p!s,$!y4%{!y407!y47}Q2Mf|!x3&8!s=+8!y4'7!y4/7f|!y42!vc+}Q3;f~!vc~!vcY|!vcM!sQ$r!s,%p!s,$!vc%|!vc09!vc7~Q2Mf}!vc&:!s=+9!vc'9!vc/9f}!vc/!|o=p+01AQ2Mp+01@!t'&;!|u0!s@,!|x8~!|x6~!|xBp+01C!#>:98<!#>:0gQ1L!tQ%3;!t{%!xm~!xmX~!xmM!sQ$r!s,%p!s,$!xm%~!xm0=!xm6p+01B!wn&A!wn&>!wn+<!%>d'!sN%!vA~!vAW!x-$!vDL!sT+r!s0+p!s0'!vM$!s3&!vP-?!{b/?!vB%!{e0!vi3C!vi&B!vi&@!vi+=!{>$SO1S8A!sH,O3S8Bf0!$5'%!su%!s[3!wF+C!wF~!wF\A!wFPA!wF+A!wF+A!wF/A!wF0CQ74!wF+C!vU&eQ7HO1O3S8D!wN<D!wN&C!wN&E!vq+>Q!wF%!s@%!#3/&ef0O1Q8BQ7[Q!#bM'TQ8A!#bE&S!#bE2T!#bE'8A!#bE%!#b@$!#=U&E!sM$SQ!&V2%:!sj$dO3S8FQ8AO3Q3rQ1;Q8AQ1;!u75F!u7&!&<R$S8G!u7+@f0!s?,O3i2E1b!yV$ES8Hf1Q2Tf0O6!sx5E!sx&!vS%S8I!sx+?!#74%!vm'g03K]S8J!#8%=G!ss&F!ss&K!#8%3F!#8%;!t[$O1O1S8L!#8/0!s@'2S8M!#85AI!#B2$N!#886O!#88&f@Q4u!|d'!v`-!tq&!&@N7@Q2XO2!tx,D!tx%P!tx5!&@91AQ2]O2Q2^!ta'!u/01DfB!#Ih%p+01H!#:D:Qf0g03L7S8R!t_+!%OW$2W!ya'5Q2W!ya&SQ2`eS8TO2S8U!#33/F!#33~!#33ZD!#33OD!#33'D!#33'D!#33-D!#33/Vg03LUS8WQ7GQ8TO2O2O1Q8Pf<Q8TO1S8X!~'$;Q8PO2S8YO6!wb&8UQ8PO3S8ZQ!w<+A!w<'\!w<-\!w<&[!w<%\O2S8]!w<0G!w<~!w<\E!w<PE!w<+E!w<+E!w</E!w<-Q!w4&\!w4&2^f=Q8\O1!w1&2^O2!w-,]!|+$Q!%XI-B!|}$S8^!}$,F!}$%_!}$5F!~z%`!se,C!}'3S8a!}-3D!}--J!}-5S8bO2!#73&_!sZ$CQ1;!#b^$!tF%G!#Eb$!#6d$!y['_O2Q8^f1O6Q4uQ8aQ8bQ8`f1i2F2_H!sR$F!tY%f<f1g03M_S8cf1Q2gQ2gQ47f0O5O2i2G2Hr!sU$G!s+$1O4O4i2H3A21pB212Hi2I3A10!s3$I!sD%J3Hms!s7$J!#9l$i2K4__rc!s4$K!so$Ji2L4Hinv!s4$L!&@W$n211100001012!s/$0!#?d$Di2M3Hf!tX%M!sSEN2H!&Kp$N!sRC!#72%!sL&0!sL-!#x}$i2O1e!u-$Oi2P4Hsok!s4$Pi2Q3Hfb!s3$Qi2R3Hv!s3%Ri2S5Hpin!uy%Si2T4Hsc!v@%Ti2U3Hs!v$%U!#Kh5!&-H0T!&-/+!&,$-ei2V2H!xa%V!#z@$cQ!&,4$!&/\$!%c%+!%~5%Q3kQ46Q3lQ3iQ3nO4S8d!#}k'3S8eQ!%}q?Q!%}l/3sQ49Q4;Q!%xH4!sL$!%99q!$m9,2QO2S8f!$m<&8g!$i~C!%s%,b!$i|DQ1rQ1cf0!t7&hQ!%m;-2O2!%=6$!%ln7!%|_-f2f@!$Dn1!%l'$4ieQ!%gi/!wL,f0Q1cQ4lQ4k!%gS18dO4eQ!%gF$Q!%gA68eO3O4S8ieQ8iQ!%g<$!%g/'8dQ4rO3S8j!%ft28jO4S8keQ8kQ!%`k'58Q5[Q!%PF-!%If-!%>z-!%;j-!%5T-!%15-!$~D-!$wb-!$pm>!yYY!xy-!$sBDQ1rQ8hQ!$ry0!x+%nO1f5O!%=d/!$ml<!$f9%Q!$bY%!$QJ$6{Q6zQ!$Gr+Q!$Gm-46Q!$Gm+8lQ!$GI0!$EO$!$E%2Q!$D|%UO1S8mQ!$?^+!$D|+!$Do4!$Dg'!$D_'!$DW'!$DO'!$DG4!$D?=!$D7'!$D/'!$D#'!$Cw'!$Co'!$Cg'!$C_'!$CW'!$CO'!$CG+BQ3TO1Q!$A_S8n!#N-&Q7IQ7KQ7LQ!$6T,7QO9S8oQ8jQ45Q!$593!s@$O4S8p!$59&Q!$541!wf%!$4l/8p!$4l$Q!$0x<Q7_Q7`Q7aQ8oO1S8q!$-97Q7cQ7dQ8qO!$,}'8rQ!$,i3Q!$,d,8o!#Xn'!$,P7Q7i!tA&s!#l]'`fqQ7l!s=&t!$,AI7nQ!u+08rQ!$&P?!tg/!$&<7!t_-nfrQ!tW:!#;T5!$&$0V!$&$+!$$y:7s!u15!#~0>!u1/!#}t7!u1-sft!u15!tF'vQ8q!#{?,8rQ!#z}?!tF/!#zi7!tF-vfu!tF3!vI7!#zU/V!#zU+!#yN47{Q8q!#vq,8rQ!#vW<7}!t{0!#sf7!t{-}fx!t{4!t4+!#sL<81!t4/!#p[8!t4,81fy!t41!v/6!#pG0V!#pG+!#o=48rQ!#o%<87!ti0!#l87!ti-7f|!ti2!#l8,89!sr0!#iG7!sr-9f}!sr/!u[7!#i,/Vp!#i,-!#g{<8=!tU0!#e%48?!tU/!#b:%!tX0!s`%!#ax2UO1S8up!#ax/v!#axD8CQ8m!#Ro$!#^t1!#^Z0!t$$!#^Z7v!#^Z/VQ8u!#^Z&U!#^Z2V!#^Z+u!#^Z=U!#^Z,U!#Sa%wQ8u!#^Z+uQ!#]i$V!#]i,!#]O0!wV$!uH+!#]J4!#]00!sT$!#]0'!#[oF!sX$!#[o'8Qf0!#Uz%!#Ye'8VQ8WQ8n!#Vq-Q8XQ8YO6Q8Z!#RL/A!#RL%xQ!#^9&8M!#Rj/!#R'2y!#R'2C!#xa$!#^61S8z!#Qz+L!#Qz-8_!#Qn2LO2Q8x!vo$4uQ8yQ8z!tT$!$hL=!%dK9!%Mn51Q3x!%YI0!s2/O!%MV`8fQ!&=P-!%Km`OQ4`Q!#LV'!%J:+\!%7/I!%6u'WQ2Qf0!#L#$!#P&$f3!#L#4!s+$>f0!#W=,!x\,!#Ve%HO1f2fN!|;&!#GA%pB0!#b&'f;f1Q!#VB$!&zS02dQ!&z#$!#VX-!tu$!#VR,!sv$I!s0+!#V7%!s+$!#V/%!s+$L!#T~GM!sLH!#Urc!tl$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!#U?DV!#U?9!s/$Vf0O1n200212E!tR%2!t[$!s'$i2W2b!tZ%W!s+$Ei2X4C18!s:%Xi2Y5Vwr!&On%Yi2Z3Vti!s3$Zi2[6Vinlen!s6$[i2\3Va!sC%\i2]3Vn!s3%]i2^3Vhw!s3$^i2_3Vi!&Oq$_i2`3V!#[6%`i2a3Vsl!s3$ai2b5Vlo!#Y$%bi2c4V!#Xe&ci2d7Vhshif!&QH$di2e6Vhmas!sU%ei2f3Vh!sq%fi2g3Vh!sa%gi2h6Vw!sP+hi2i3Vp!sP%ii2j4Vwsz!s4$ji2k3Vw!sA%ki2l3Vw!sk%li2m2M!wk%mi2n3MS!vN%ni2o3_H!xq%oi2p3Hg!#\f$p!yF+0!yF>F!yF7!sL/i2q2H!&Wh$q!z@?212D!$2B=D!#:G&L!#:G,LO2dO3Q1;ef!#;m$!yz/!&|l0BO1O2Q8FQ1;eQ8wQ1;e!$s^0!sh&!#n@10Q8S!#n@&!sj$!$%=2B!#n701Q8[!#n73!#Lu,!#3%$8SQ!'-_-2c!#iN,c!uJ%!sO&[!#3R%!#C{$hO!'LF&!$4;$F!#nx8!#^x/r4Lil!v~%ri2s4Lai!s4%si2t4Ln!s4&ti2u3L!z1&ui2v3L!yQ&vi2w3LIN!s3$wi2x5Lstrm!s5$xi2y3LH!#4g$yi2z3LPV!s3$zi2{2L!}X%{i2|2L!z;%|i2}3Ls!}T%}i2~!t|'~i302O8pB0130i312HW!s2$1i322HK!s2$2i333HRI!s3$3i341s!s1$4i351m!s1$5i364reg!s?%6o").
Qed.

Definition ol_clob : list reg := 1%bv :: c_clob.

(** the outer loop from + 0x1c0, fuel above avail_in *)
Lemma ol_loop : forall f regs m s,
  SRI m s -> SC s -> OI s -> OREGS regs s -> 3 <= ds_lookahead s -> cs_avail_in (ds_strm s) < Z.of_nat f ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word) m s6p_rom)
                 (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word) m' s6p_rom)
    /\ SRI m' (setdict_outer f s) /\ SC (setdict_outer f s) /\ OI (setdict_outer f s)
    /\ ds_lookahead (setdict_outer f s) < 3 /\ getr R 10 = zw (ds_lookahead (setdict_outer f s))
    /\ (forall r : reg, reg_in r ol_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HLFimg Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  induction f as [|f IH]; intros regs m s HRI HK HOI HOR H3 Hf.
  { destruct HOI as (HW & _). pose proof (wf_ai _ _ _ HW). lia. }
  pose proof HOI as (HW & Hih & Hhw). pose proof HOR as (O8 & O2 & O21 & O10).
  pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_wsr _ _ _ HW) as Vwsr.
  (* + 0x1c0 .. + 0x1e8 *)
  destruct (oh_entry regs m s HRI HK HOI HOR H3) as (R1 & Hms1 & HIR1 & HIV1 & Hfr1).
  (* the insert loop *)
  set (str := ds_strstart s) in *. set (n := ds_lookahead s - 2) in *.
  assert (En : str + ds_lookahead s - 2 - str = n) by (subst str n; lia).
  destruct (is_loop (Z.to_nat n) R1 m s str (str + ds_lookahead s - 2) ltac:(rewrite En; lia) ltac:(lia)
              HRI HK HIR1 HIV1)
    as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HIR2 & HIV2 & Hfr2).
  rewrite En in HRI2, HK2, Hstr2, HIR2, HIV2.
  cbn [setdict_outer]. replace (MIN_MATCH <=? ds_lookahead s) with true by (symmetry; apply Z.leb_le; exact H3).
  cbv zeta. change (MIN_MATCH - 1) with 2. fold str. fold n.
  destruct (setdict_inner (Z.to_nat n) s str n) as [s1 str1] eqn:E. cbn [fst snd] in *. subst str1.
  pose proof (z3_inner (Z.to_nat n) s str n) as Z3. rewrite E in Z3. cbn [fst] in Z3.
  destruct (z3_fields s s1 Z3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  destruct HIR2 as (B8 & B2 & B21 & B16 & B17 & B5 & B10 & B11 & B13 & B12 & B15 & B14).
  destruct HIV2 as (Vsh & Vhm & Vwm & Vstr & Vsl2 & Vih2 & Hwb2 & Hpb2 & Hhb2).
  pose proof HK2 as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  set (e := str + ds_lookahead s - 2) in *.
  (* + 0x238 .. fill_window *)
  destruct (oh_tail R2 m2 s1 e HRI2 HK2 B8 B2 B21 B12 ltac:(lia))
    as (R3 & m3 & Hms3 & HRI3 & A1 & A10 & Hfr3).
  set (s2 := set_lookahead (set_strstart s1 e) 2) in *.
  assert (HK3 : SC s2) by (subst s2; apply SetDict6pA.SC_lookahead, SetDict6pA.SC_strstart; exact HK2).
  assert (HW3 : fw_wf ws hs s2).
  { subst s2 e. replace (str + ds_lookahead s - 2) with (str + n) by (subst n; lia).
    subst str n. apply fw_wf_after_inner; try assumption; lia. }
  (* fill_window *)
  destruct (sd_fw R3 m3 s2 ((waddr! (AddrP.f_deflateSetDictionary + 0x1f4)) : word) HRI3 HK3 HW3
              ltac:(subst s2; dsred; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)
              ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite (Hfr3 2%bv eq_refl); exact B2) A10)
    as (R4 & m4 & Hms4 & A2 & Hfr4 & HRI4 & HK4 & HW4).
  set (s3 := fill_window s2) in *.
  destruct (fw_props s2 ltac:(rewrite (wf_ws _ _ _ HW3); lia) ltac:(exact (proj1 (wf_ins _ _ _ HW3)))
              ltac:(rewrite (wf_hmask _ _ _ HW3); pose proof (wf_hsr _ _ _ HW3); lia))
    as (C1 & C2 & _ & C4).
  fold s3 in C1, C2, C4.
  assert (C3 : 0 <= ds_ins_h s3 < 2 ^ 16) by (apply C4; exact Vih2).
  assert (Q8 : getr R4 8 = zw S) by (rewrite (Hfr4 8%bv eq_refl), (Hfr3 8%bv eq_refl); exact B8).
  assert (Q21 : getr R4 22 = zw 2) by (rewrite (Hfr4 22%bv eq_refl), (Hfr3 22%bv eq_refl); exact B21).
  (* + 0x248 *)
  destruct (oh_check R4 m4 s3 HRI4 HK4 HW4 Q8 A2 Q21) as (R5 & Hms5 & A10' & Hfr5).
  assert (Ls2 : ds_lookahead s2 = 2) by reflexivity.
  assert (As2 : cs_avail_in (ds_strm s2) = cs_avail_in (ds_strm s)) by exact (f_equal cs_avail_in E13).
  rewrite Ls2, As2 in C1.
  assert (Hhw3 : 0 <= ds_high_water s3 <= 2 * ws).
  { assert (Hh2 : ds_high_water s2 = ds_high_water s) by exact E12.
    assert (Hw2 : ds_window_size s2 = ds_window_size s) by exact E3.
    pose proof (wf_wsz _ _ _ HW) as Vw. pose proof (wf_wsz _ _ _ HW4) as Vw4.
    pose proof (hw_fw ws hs s2 HW4 ltac:(rewrite Hh2, Hw2, Vw; lia)) as H. fold s3 in H. rewrite Vw4 in H. exact H. }
  assert (HOI3 : OI s3) by (unfold OI; split; [exact HW4|]; split; [exact C3 | exact Hhw3]).
  assert (Hms : msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word) m s6p_rom)
                  (mkst R5 (if 3 <=? ds_lookahead s3 then ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word)
                            else ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word)) m4 s6p_rom)).
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
  assert (Hfr : forall r : reg, reg_in r ol_clob = false -> getr R5 r = getr regs r).
  { intros r Hr.
    rewrite (Hfr5 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr4 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    reflexivity. }
  destruct (Z.leb_spec 3 (ds_lookahead s3)) as [L3|L3].
  - (* loop again *)
    assert (HOR3 : OREGS R5 s3).
    { unfold OREGS. rewrite (Hfr5 8%bv eq_refl), (Hfr5 2%bv eq_refl), (Hfr5 22%bv eq_refl).
      split; [exact Q8|]. split; [exact A2|]. split; [exact Q21 | exact A10']. }
    assert (Hf3 : cs_avail_in (ds_strm s3) < Z.of_nat f).
    { rewrite Nat2Z.inj_succ in Hf. lia. }
    destruct (IH R5 m4 s3 HRI4 HK4 HOI3 HOR3 L3 Hf3) as (R6 & m6 & Hms6 & HRI6 & HK6 & HOI6 & L6 & A6 & Hfr6).
    exists R6, m6. split; [eapply msteps_trans; [exact Hms | exact Hms6]|].
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HOI6|]. split; [exact L6|]. split; [exact A6|].
    intros r Hr. rewrite (Hfr6 r Hr). exact (Hfr r Hr).
  - (* done: the final stores *)
    rewrite (sdo_stay f s3) by (unfold MIN_MATCH; lia).
    exists R5, m4. split; [exact Hms|]. split; [exact HRI4|]. split; [exact HK4|]. split; [exact HOI3|].
    split; [lia|]. split; [exact A10' | exact Hfr].
Qed.

Definition sd_clob : list reg := 1%bv :: 22%bv :: c_clob.

(** + 0x1ac (a0 = s) .. + 0x250: fill_window, then the outer loop *)
Theorem sd_loops : forall regs,
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 10 = zw S ->
  ds_lookahead ds = 0 -> 0 <= ds_high_water ds <= 2 * ws ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x158)) : word) mem s6p_rom)
                 (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word) m' s6p_rom)
    /\ SRI m' (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ SC (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ fw_wf ws hs (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ 0 <= ds_high_water (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) <= 2 * ws
    /\ ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) < 3
    /\ getr R 10 = zw (ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)))
    /\ (forall r : reg, reg_in r sd_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HLFimg HROM Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  intros regs O8 O2 O10 L0 Hhw0.
  pose proof (SetDict6pA.SRI_init mem S sp p zp ds ROM HFW HROM) as HRI0.
  pose proof (SetDict6pA.SC_init mem S sp p zp ds HFW) as HK0.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW0.
  pose proof (wf_ai _ _ _ HW0) as Vai.
  (* the jal *)
  assert (J : exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x158)) : word) mem s6p_rom)
                          (mkst R ((waddr! AddrP.f_fill_window) : word) mem s6p_rom)
                /\ getr R 1 = ((waddr! (AddrP.f_deflateSetDictionary + 0x15c)) : word)
                /\ (forall r : reg, reg_in r [1]%bv = false -> getr R r = getr regs r)).
  { prep HRI0.
    run SP0 3%nat (@nil bool) NoReads (@nil (Z * expr)) (@nil (nat * Z)) (@nil Z)
        (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))).
    exists R. split; [exact Hms|]. symex_reg HR (1%bv : reg) as A1.
    split; [rewrite A1; apply bv_eq; vm_compute; reflexivity | fr_weak Hfr]. }
  destruct J as (R0 & Hms0 & A1 & Hfr0).
  destruct (sd_fw R0 mem ds ((waddr! (AddrP.f_deflateSetDictionary + 0x15c)) : word) HRI0 HK0 HW0
              ltac:(rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)
              ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite (Hfr0 2%bv eq_refl); exact O2)
              ltac:(rewrite (Hfr0 10%bv eq_refl); exact O10))
    as (R1 & m1 & Hms1 & A2 & Hfr1 & HRI1 & HK1 & HW1).
  set (s1 := fill_window ds) in *.
  assert (B8 : getr R1 8 = zw S) by (rewrite (Hfr1 8%bv eq_refl), (Hfr0 8%bv eq_refl); exact O8).
  destruct (first_check R1 m1 s1 HRI1 HK1 HW1 B8 A2) as (R2 & Hms2 & A10 & A21 & Hfr2).
  destruct (fw_props ds ltac:(pose proof (wf_wsr _ _ _ HW0); lia)
              ltac:(exact (proj1 (wf_ins _ _ _ HW0)))
              ltac:(pose proof (wf_hmask _ _ _ HW0); pose proof (wf_hsr _ _ _ HW0); lia))
    as (C1 & C2 & C3 & _).
  fold s1 in C1, C2, C3.
  assert (Hhw1 : 0 <= ds_high_water s1 <= 2 * ws).
  { pose proof (wf_wsz _ _ _ HW0) as Vw. pose proof (wf_wsz _ _ _ HW1) as Vw1.
    pose proof (hw_fw ws hs ds HW1 ltac:(rewrite Vw; lia)) as H. fold s1 in H. rewrite Vw1 in H. exact H. }
  assert (Hms : msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x158)) : word) mem s6p_rom)
                  (mkst R2 (if 3 <=? ds_lookahead s1 then ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word)
                            else ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word)) m1 s6p_rom)).
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1 | exact Hms2]. }
  assert (Hfr : forall r : reg, reg_in r sd_clob = false -> getr R2 r = getr regs r).
  { intros r Hr.
    rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr0 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    reflexivity. }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  - assert (HOR1 : OREGS R2 s1).
    { unfold OREGS. rewrite (Hfr2 8%bv eq_refl), (Hfr2 2%bv eq_refl).
      split; [exact B8|]. split; [exact A2|]. split; [exact (A21 L3) | exact A10]. }
    assert (HOI1 : OI s1).
    { unfold OI. split; [exact HW1|].
      split; [destruct (C3 ltac:(left; rewrite L0; unfold MIN_MATCH; lia)) as [C|C]; [unfold MIN_MATCH in C; lia | exact C]|].
      exact Hhw1. }
    destruct (ol_loop (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) R2 m1 s1 HRI1 HK1 HOI1 HOR1 L3
                ltac:(rewrite Z2Nat.id by lia; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HOI3 & L33 & A3 & Hfr3).
    exists R3, m3. split; [eapply msteps_trans; [exact Hms | exact Hms3]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact (proj1 HOI3)|].
    split; [exact (proj2 (proj2 HOI3))|]. split; [exact L33|]. split; [exact A3|].
    intros r Hr. rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)). exact (Hfr r Hr).
  - rewrite (sdo_stay _ s1) by (unfold MIN_MATCH; lia).
    exists R2, m1. split; [exact Hms|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact Hhw1|].
    split; [lia|]. split; [exact A10 | exact Hfr].
Qed.

End SDC.
End FXG.
