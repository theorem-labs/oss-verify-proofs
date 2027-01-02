(*                   (zlib 1.4): the P twin of flush's 1.4                   (                                ) on the dsl plain 1.4 image, by        's route:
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import BuildTree6_1p BuildTree6_2p BuildTree6_3p BuildTree6_4p BuildTree6_5p BuildTree6_5bp BuildTree6_6p BuildTree6_7p BuildTree6_8p BuildTree6_9p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6_10p () := KReplay.lz_vm "#$4KC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3D6P=BuildTree6_1p3FRMC9!szZ2E16MemRel6mappedC56Stdlib6ZArith6BinInt1Z3sub!wS>Z02!uq25Logic2eq00C8!tmZ8PropExec4getrK!wED!xZ-!tR-4True01C!se@4BvWf!vf_:SymEx2Expr2zw!v'83and00!wsf4cell!y_a2DP5DPImg5psegs!xf=addK!{;;3nat!|J/!sE7!w>B;bv_unsigned!yX:x00I!yX[6CatSim6msteps!zIhmkst!}{e6Segs6p7s6p_rom!#3>;4bool!yKa9!zX%Tac6reg_in!ww<4lis!x??!sF%1K!t{A2!t{_7BitsLib3BRH!zS<2le!#4:?1!tP_8DSLayout8dsl_SIZE!|'=pow!t9h=p_pending_buf!{n9or!#3Bg;sub_franges!{t\5Hoare6ret_ok!{s\8ZlibSpec6zmodel9TreeModel4toff!w==mul!tCv5tsizeC!wC76eq_ind!#3Dd9u64_!wC$!{C>t!{C,5Lists7ListDef6Forall02I!xv_!~m%8sideco!#:0c!st'c_denot!#4Wh3mkEC!#9M;appI!~]?!#6+jNoVals!#C7sstF!z|l6ZIface8arr_make!wEjF0'K!yyo5K!#B8h4expr02!tjp6!#6Se<cell_read_at!#3H78!#3H$_r!~V<>pow_pos_nonnegI!#FI<0!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!ud$!#K|=!#>/$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PE!zf%!stC3Op2!#B->!u'$1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#M@72eq!#CdC1!t:A=!t:0C!y1<4fin!#P|<6modulo!sF=of_nat!sF<9mod_small!z=F8!sJF5!x\E1!x\I3!sMI!t?F7!wp<!#Vk&2!#@?d3rdn!#Rujed!u$D1!#[c:?!s<26BvBase=bytes_le_to_Z!#;Dh9symex_re!yv=4la!|Q/!#?j53!#CJB1!#BTe9scs!#BUn=!tj%_of_rev!#3%73and!u2a!t=,7pins_ok!#7[<prod00I!#>{n0K!t<A1!~lF3!}SE!sI7!#<n:!#8vD5Psatz06!sOK2!tLN!ug7!#=V+3!sD@1!t_K5!sOK7!vyE!#5qE4!#4ajvv!{Qi8vb_goals!{R<3nat!#gD]!#J72;LmatchModel8pb!#Q&%!uB^7TreeMem8hv!ss&!tyxwb!t+b!#N476pAextra_view_bound'!#O>r8stree_dl!z:j3vf!#6fi8f!z;&!#7]irg!su$!#W'e6region00K!srm!#<Gf7flat_ok!#W&<snd!t6f6sok!t5@fs!#=qi8!w{&!xrj;!#AZ$soundC<!|Wc>!|W/0p3FXG4Walk5stC1!#ZllDirs!z#f9sym_state01!#W~o3!stp1!}Vgsentry!#Ba`!vU5!#bPf3run!{2j!uZ$!ti%!}@<6length!#bV=N00!#uA@5bv_eq!#4Lfregs_ok!#4/g_reg!#8gjchanged!stjsr_pins!u\f5sr_i!#7Vginv!w?i4s_pc!snf9mem!#Oid!vF+_logC!#44izw_u!#\U9x01!#dT;tra!xch6sr_getC3!}J%7tactics<f_equal_help!zhi:!#|E$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variable (t : tree_id).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation SP := (sp - 144).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).
Local Abbreviation U := (bt_upd ds t).
Local Abbreviation SDA := (SDA R6p).
Local Abbreviation STP := (STP R6p).
Local Abbreviation EXP := (EXP R6p).

Hypothesis HH : BTH F mem0 mem S p PBL ds ra sp.

Let Hret : ret_ok ra := bth_ret _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := bth_L _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bth_FS _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 144 := bth_fr _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := bth_br _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6p mem := bth_rod _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 144 <= sp <= 2 ^ 63 := proj1 Hcf.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Abbreviation GB := (BuildTree6_1p.GB S sp).
Local Abbreviation CI := (BuildTree6_1p.CI F mem0 S p PBL sp).
Local Abbreviation FRM := (BuildTree6_1p.FRM sp).
Local Abbreviation stree_dl := (BuildTree6_1p.stree_dl t).
Local Abbreviation stF := (BuildTree6_1p.stF t).
Local Abbreviation L1REGS := (BuildTree6_1p.L1REGS S sp t).
Local Abbreviation X0 := (BuildTree6_1p.X0 ds t).
Local Abbreviation L1 := (BuildTree6_1p.L1 t).
Local Abbreviation tsize_elems := (BuildTree6_1p.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6_1p.elems_range t).
Local Abbreviation dsc_off_val := (BuildTree6_1p.dsc_off_val t).
Local Abbreviation SDA_range := (BuildTree6_1p.SDA_range t).
Local Abbreviation STP_range := (BuildTree6_1p.STP_range t).
Local Abbreviation EXP_range := (BuildTree6_1p.EXP_range t).


Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [BuildTree6_1p.stF].

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ].

(* [comment removed for export] *)
Local Ltac run_with C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs C fuel dirs rdv pinsv vbv NoRegions pv NoVals ((BuildTree6_1p.stF t) FC DL HP DP BC) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition stC10 : cfg := CFG BuildTree6_6p.FB6p [] [EVar 35%nat] [AddrP.f_build_tree] [].

Definition VB10 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 64);
   (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64);
   (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC10 VB10 fuel dirs rds pins pv FC DL HP DP BC.

Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma epi_blk : forall regs (regs0 : bvmap 5 word) m,
  FRM m regs0 -> mapped m SP 144 -> getr regs0 1 = ra -> getr regs 2 = zw SP ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x888)) : word) m s6p_rom) (mkst R ra m s6p_rom)
    /\ getr R 2 = zw sp
    /\ getr R 1 = getr regs0 1 /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9
    /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19 /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21
    /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25
    /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HLb Hret Hsp Htt.
  ltac2:(KReplay.run1z (kr_t_BuildTree6_10p ()) [] "#-4tp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1=Q1<g003LS1>Q!sv&8!sS%?O1pB1!tg%3np,2spf0f1O3g005Bf1g006LS1@!s@$g006iS1A!tV11Q!tR%BO1S1C!s}%D!s,%EO2S1FQ1E!sv$7GS1G!tY%7aS1Hf3g008hS1IQ15Q1A!uI$g009KS1Jg009gS1K!sA-O2dO3O2p,2raO3Q!sr$Q1Hf5Q!sh,!v6,LQ1JQ!sf&L!sa&g00:JS1MQ1FO1S1N!te$;TS1Og00;oS1Pg00=7S1Qf4g00>DS1RQ1FQ!ui01!v[$S1SO1!s$%S1TO2S1Ug00>aS1VQ!s%7g00?@S1W!sW%XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^g00?_S1_Q1;!uW33O1Q1JO3S1`O2O2O5Q1OQ1PQ1Qf4Q!t|0!xv$aO1S1bO2S1cQ1^Q!sy8!uD$d!s|&e!s|B!uz+!s%%!w3&fO1S1g!v/,hO2S1i!t@<!yA$j!t@&k!t@H2Q1f!t+'l!s,%mO2S1n!t3<CO1S1o!t3&p!uMK2!uM/qO1S1rO1S1s!tJ'tO2S1u!tC<1!uS$O1S1v!tH&w!uUK!t;$xO1S1yO1S1z!sm%{O2S1|!t><!sa%4O1S1}O1S1~O1S20!tI%21!ukK4O1S22O1S23!u^&24O2S25!u^?}!sO%6!t;&7!t;E!tk$8O1S29O1S2:O2S2;!t1;23O1S2<!t+&=!t+?DO1S2>O2S2?!u#>!uW%@O1S2A!s|&B!s|?:O1S2CO2S2D!s|<yO1S2E!st&F!st?lO1S2GO2S2H!vs?x!vs%I!sy&J!sy?zO1S2KO2S2L!sy<sO1S2M!st&N!st'!sq3!w[%OO2S2P!tl?r!tl%Q!sv&R!sv%!s+$!s$4g00@IS2SQ!#9x%Og00@cS2TQ1Qg00AlS2Up,2fxf8!t3$;!zT41!s/-!s2%2Q29!#3k&!s$3S2V!te&Wf6g00C3S2XO5Q!t4'0p,2raf6Q2XO5O3!vq$!#98&0!u]'L!si&YO2Q1Mp,2spO1O3S2Z!sV3`O2S2[Q1Hf7!s3&\!s{5eO2S2]!sK&eO2!sH5kO2S2^!sH&k!sH7pO2S2_!sH&p!sH7wO2S2`!sH&w!sH621O2S2a!sH%!~t$!sH47O2S2b!sH&7!sH7=O2S2c!sH&=!sH7BO2S2d!sH&B!sH7FO2S2e!sH&F!sH7JO2S2f!sH&J!sH7NO2S2g!sH&N!sH7RO2S2h!sH&R!sH%6Q15O1S2iQ1Gg00DDS2jg00DdS2kf0g00F1S2lQ2iQ1`Q!s/%2Y!s/&1e!s/'k!s/'p!s/'w!sS'1!s/'7!s/'=!s/'B!s/'F!s/'J!s/'N!s/'Rg00FQS2mQ2iO1O3!s$=S2n!|k$G1S2oO3S2p!us,2f!xX$qQ1Hf:f!xW$!#Cd$i201rpB1120!}d9!s$'i211RpB0121O2f3!#31%6Q1U!~v,2\!#4B07Q!#?C18Q!#?,47Q!#>N18Q!#>847Q!#=f18Q!#=P47Q!#<n18Q!#<S47Q!#;{18Q!#;U47Q!#;$18Q!#:e47Q!#:B18Q!#:+47Q!#9q18Q!#9S47Q!#9@18Q!#9&47Q!#8o18Q!#8T47Q!#8A18Q!#8'17Q!#7p18Q!#7U@!t',8!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=68!x=39!x=38!x=39!x=@Q!#<e,Q2TQ1Q!#;M'<Q2Wf:Q!#;a6:!#;a,!#;7-!#;,$;Q1`!#6l0!#:x$;!#;,%r!sA0^!sA&!#:q1!#:g$;!#:g3!#:]$;!#:]3!#:S$;!#:S3!#:I$;!#:I3!#:?$;!#:?3!#:5$;!#:53!#:'$;!#:'3!#9y$;!#9y3!#9o$;!#9o3!#9e$;!#9e&2iQ!#7='!#74$>!#74-!#7/F!#7&'0!xq&:!}M02r!yY1;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F6;!}F3<!}F3;!}F3<!}FA!t%+<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn6<!wn3=!wn3<!wn3=!wn>!#64=@Q2Wf>!#647>!#64??!#J;%s!#674?!#67%t!#674?!#J7%u!#6:4?!#J0%v!#6=4?!#J%%w!#6@4?!#Iz%x!#6C4?!#Is%y!#6F4?!#Il%z!#6I4?!#Ie%{!#6L4?!#I^%|!#6O4?!#IW%}!#6R4?!#IP%~!#6U4?!#II$30!#6X7B!#6Xc>!}J02u!y{1?!}C3@!wH%31!sN4u!sN3wO2S32!sN4!}I1@!wb%33!sN3!}L2@!wo%34!sN4;!sN3=O2S35!sN4?!sN3BO2S36!sN4D!sN3FO2S37!sN4H!sN3JO2S38!sN4L!sN3NO2S39!}^-?!}^3@!xb&:!}a:!t,+@!we3A!we&;!tU1@!we3A!we&<!sN4!we1A!we&=!sN3!we2A!we&>!sN4;!sN3!we$?!sN4?!sN3!we$@!sN4D!sN3!we$A!sN4H!sN3!we$B!sN4L!sN3!we$C!we-@!we3A!we&D!we7!#6F=DQ2WfB!#6F7B!#6F?C!#ET9C!#YN3!#6@$C!#EQ9C!y4&E!#6=4C!#ET9C!#ET9C!#ET9C!#ET9C!#ET9C!#ET9C!#ET9C!#ET9C!#ET<F!#5zcB!|u03E!y[1C!|k3D!#?r5C!|h3D!#?r5C!|e3D!#?r5C!|b3D!#?r5C!|_3D!#?r5C!|\3D!#?r5C!|Y3D!#?r5C!|V3D!#?r2C!|S3D!#?r;!s},D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx6D!vx3E!vx3D!vx3E!vx:!#4H=HQ2WfF!#4H7F!#4H?G!#4H9G!#4H9G!#4H9G!#Rs9G!#:F%F!#4H4G!#4H9G!#4H9G!#4H9G!#4H9G!#4H9G!#4H9G!#4H9G!#4H<J!#4HcF!|003F!yS1G!|%3H!|%6G!|%3H!|%6G!|%3H!|%6G!|%3H!|%6G!|%3H!|%6G!|%3H!|%6G!|%3H!|%3G!|%3H!|%;!s{+H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ6H!vQ3I!vQ3H!vQ3I!vQ8!#3R=LQ2WfJ!#3R7J!#3R?K!#3R9K!#3R9K!#3R9K!#3R9K!#@q9K!#Fb%G!#3R4K!#3R9K!#3R9K!#3R9K!#3R9K!#3R9K!#3R9K!#3R<N!#3RcJ!{a03G!yQ1K!{Z3L!{Z6K!{Z3L!{Z6K!{Z3L!{Z6K!{Z3L!{Z6K!{Z3L!{Z6K!{Z3L!{Z3K!{Z3L!{Z9!sy+L!v&3M!v&6L!v&3M!v&6L!v&3M!v&6L!v&3M!v&6L!v&3M!v&6L!v&3M!v&3L!v&3M!v&6!~\>PQ2WfN!~\8N!~\@O!~\:O!~\:O!~\:O!~\:O!~\:O!#?,9O!#R0%H!~\5O!~\:O!~\:O!~\:O!~\:O!~\:O!~\=R!~\dN!{:03H!yO1O!{33P!{36O!{33P!{36O!{33P!{36O!{33P!{36O!{33P!{33O!{33P!{37!sw+P!u[3Q!u[6P!u[3Q!u[6P!u[3Q!u[6P!u[3Q!u[6P!u[3Q!u[3P!u[3Q!u[4!}f>TQ2WfR!}f8R!}f@S!}f:S!}f:S!}f:S!}f:S!}f:S!}f:S!#=A9S!#\`%I!}f5S!}f:S!}f:S!}f:S!}f:S!}f=V!}fdR!zk03I!yM1S!zd3T!zd6S!zd3T!zd6S!zd3T!zd6S!zd3T!zd3S!zd3T!zd5!su+T!u43U!u46T!u43U!u46T!u43U!u46T!u43U!u43T!u43U!u42!|p>XQ2WfV!|p8V!|p@W!|p:W!|p:W!|p:W!|p:W!|p:W!|p:W!|p:W!#;U9W!#fB%J!|p5W!|p:W!|p:W!|p:W!|p=Z!|pdV!zD03J!yK1W!z=3X!z=6W!z=3X!z=6W!z=3X!z=3W!z=3X!z=3!ss+X!te3Y!te6X!te3Y!te6X!te3Y!te3X!te3Y!te0!{z>\Q2WfZ!{z8Z!{z@[!{z:[!{z:[!{z:[!{z:[!{z:[!{z:[!{z:[!{z:[!#9i9[!wl$S3K!{z5[!{z:[!{z:[!{z=^!{zdZ!yu03K!yI1[!yn3\!yn6[!yn3\!yn3[!yn3\!yn1!sq+\!t>3]!t>6\!t>3]!t>3\!t>3]!t>-!{+>`Q2Wf^!{+8^!{+@_!{+:_!{+:_!{+:_!{+:_!{+:_!{+:_!{+:_!{+:_!{+:_!#7}9_!w]$S3L!{+5_!{+:_!{+=b!{+d^!yN03L!yG1_!yG3`!yG3_!yG3`!yG/!so+`!so3a!so3`!so3a!so+!z6>dQ2Wfb!z68b!z6@c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!z6:c!#699c!wN$S3M!z65c!z6=f!z6db!y#03M!xx-c!xx3d!xx+p,3HLbg00GQp,1Fp,1Sp,1pp,3PBLO4!u8$Og00HYS3Ng00I5S3Op,1SO2S3PQ3NQ1Rp,1Sg00I!s:$Qg00JaS3RQ1L!$]3&1Q!$hP$S3SO1S3TO2S3UO2O2S3V!t0%Q3NQ3Og00K>S3Wp,1pO1O2!t,%Q!s7'!tc&2S3XQ!sf%!tj%LQ!se$QQ!s`13X!tv%!sM+kS3Yp,1F!u%&Q2OO2Q1d!wn%!sA11!$pX4!$]~'@O1S3Z!$]s'3[!$^$'2Q1L!stA1Q!sU1A!$qX$3\O3!sZ'!ud23!xa,S3]!}o>iQ2Wfg!}o8g!}o@h!}o:h!}o:h!}o:h!}o:h!}o:h!}o:h!}o:h!}o:h!}o:h!}o:h!}o:h!#8|9h!}l=k!}l^3VQ3]p,3Hsp!yH$NQ1E!$c]$2S3^Q3N!s3$!{O$S3_O2p,4Hretg00N:!$vg$1p,3Htt!sd'!y{-!$o{&O1S3`g00O@S3ap,1tO1O2S3b!sY'RQ!s='g00PXS3cQ3\g00Q5S3d!sV'!zf&!$f~6!$nS&!s$,S3e!#:D$!t`&3O1Q!sq,!}M$!s4&!~{'!$go-S!sq1fO2S3g!{a%hO2g00RNS3iQ!$_9$m!zv$!s3$PQ1Qfm!$^I-f0O2O5i221b!w:$2fe!{r%iO6!sV&l!sV/!vp%2S3jO5g00RjS3k!w+&!uD&3OQ3jO2S3lg00T6S3mQ3jQ!#5>$2CO2S3nO2S3oO2Q3kQ1Hfo!$i1&d!${6,dO2dO3S3!xT$q!t'/!#7^%qO2S3rO2Q3mQ3rQ3n!wG$!sx%p!sx'j!sx-j!sx&sO2S3t!sx6tO2S3u!sx&u!sx1q!sx'o!sx-o!sx&vO2S3w!sx6wO2S3x!sx&x!sx1r!sx'v!sx-v!sx&yO2S3z!sx6zO2S3{!sx&{!sx1s!sx&20!sx,20!sx&|O2S3}!sx6}O2S3~!sx&~!sx1t!sx'6!sx-6!sx%40O2S41!sx541O2S4!sk$mQ42!sx1u!sx'<!sx-<!sx&3O2S44!sx64O2S45!sx&5!sx1v!sx'A!sx-A!sx&6O2S47!sx67O2S48!sx&8!sx1w!sx'E!sx-E!sx&9O2S4:!sx6:O2S4;!sx&;!sx1x!sx'I!sx-I!sx&<O2S4=!sx6=O2S4>!sx&>!sx1y!sx'M!sx-M!sx&?O2S4@!sx6@O2S4A!sx&A!sx1z!sx'Q!sx-Q!sx&BO2S4C!sx6CO2S4D!sx&D!sx&g00TRS4Eg00U3S4Fg00VAS4GQ1Qfzg00WMS4Hf|g00XWS4Ig00Y4S4JQ2lQ4J!#?X$lQ4J!#>T&!#78,4K!sA'F!s/&3j!s8'!#C:&{!$fj%S4L!sA6k!sA%M!sA6p!sA%N!sA6w!sA%O!sA521!sA%P!sA67!sA%Q!sA6=!sA%R!sA6B!sA%S!sA6F!sA%T!sA6J!sA%U!sA6N!sA%V!sA6R!sA%WQ2mQ4J!$ql@O3O3g00YRS4X!s0$Z_S4Yp,1tg00\3!t%$!#:g&OO3S4ZQ!s%-O6S4[g00]LS4\O4S4]O3S4^g00^VS4_g00_dS4`Q!%3B9!s%[^O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{Q1TQ1^Q!uW%!s:%|O1S4}O4S4~!w`$FQ4_Q4{Q1b!sP-|O1S50O1S51O4S52!sP1h!sP,!sK%3O1S54O4S55!sP1m!sP-!sK$6O1S57O4S58!sP1t!sP-!sK$9O1S5:O4S5;!sP1{!sP-!sK$<O1S5=O4S5>!sP024!sP-!sK$?O1S5@O4S5A!sP1:!sP-!sK$BO1S5CO4S5D!sP1>!sP-!sK$EO1S5FO4S5G!sP1C!sP-!sK$HO1S5IO4S5J!sP1G!sP-!sK$KO1S5LO4S5M!sP1K!sP-!sK$NO1S5OO4S5P!sP1O!sP-!sK$QO1S5RO4S5!~A%Fg00a2Q4}O1S5T!}@$FO1O3S5UO3S5VO3S5WO3S5XO3S5YO3S5ZO3S5[O3S5\O3S5]O3S5^O3S5_O3S5`O3S5ag00b@S5bQ1Qfz!#CH%3jQ3jf=g00cPS5c!#6>%4JQ1G!s2%f0O3i231zpB0123g00cnQ1LQ3T!#>_%OQ1LO2!#Cm&!s<,3UO2!#IT'000!#8t&LO2S5dg00dVS5eg00e2!sv%f1O3pB0000i242Ha!t?$4Q5dQ5e!t,'!sz/124Q1Ji256__sat1pB2125i26!s6%2!s6$6S5fQ5eQ4JQ2mg00eVS5gO1g00fBS5hQ!s3'bS5iQ4Jf1O2S5jg00g@S5kQ4J!sE$g^S5lg00hBS5m!s;'hmS5ng00iLS5oQ5og00ilS5pg00jLS5qQ4Jg00k7S5r!vo$3O2S5sg00kZS5tQ5sO4g00lAS5uO7g00laQ!t'&Q5pO2S5vg00mCf0f2g00n5S5wQ2jg00nOS5xO2S5yQ1G!s9&of0f2O2Q5xO3dg00o[!x,$Of1O3O4S5zi274__ff!v4$7i288__varmap!s8$8i295__wit!s5$9i2:4__x1!wK$:S5{!y&+f0f0O3!wF$:S5|f0Q3jO1i2;7__arith!sg$;i2<;liafast_de!t3%<g010:S5}!#Iu+3cQ1dg010ZQ1^!#MI$S5~O2g011:S60Q3jQ5~Q!x3-!wy$Q!x%&Q5jQ!wm+11]S61!vc,nQ!w^$Q5pg012AS62!sB7Q5l!s=9!x/%12eS63!vk%O2S64g013HS65!x/$Q5uO7S66!sk@Q5sg013oS67g014VS68Q4JQ!s|%!{v$69Q1;O3S6:!sy+;O7S6<g0159S6=Q5oO1Q6<O8Q5vQ5z!x4%!x$%!ww%!wo&6>!s{$!#Br%f0O2S6?Q3mf0Q3nO2S6@!#Pr'!y3$2S6AQ3mf1!#C/%!|l-:S6B!xL$f>O!|[%;!x4%O3O6O8Q2SQ5hQ1?O1S6CQ6CQ!#US%>Q6CO1S6Dg015[S6EQ1Qf{Q1MQ1Rg016aS6FQ4Hf}Q4IQ!#Cj5!#CXF|!#CX&6G!sA6!#CX$6H!sA6!#CX$6I!sA6!#CX$6J!sA5!#CX%6K!sA6!#CX$6L!sA6!#CX$6M!sA6!#CX$6N!sA6!#CX$6O!sA6!#CX$6P!sA6!#CX$6Q!sA6!#CX$6R!#CXJQ4XO3Q4[Q4\O4S6SQ4{O2S6TQ1TO2O1Q1^O4g017kS6UQ6C!yz%VO3!~}%g018MS6Wf0O1Q6FQ6SQ4}O2O3O2i2=2bs!zg$=O2eQ!#Iu%Q4]Q4~O4eQ4EQ4FQ4^Q52Q5`Q!#:H'cQ1^Q4LQ4LfoQ!#:C$4LQ!#4?&Q6G!#4@$0123!#30%5{Q5|f0!u~,}!yG+XO1!{3/Q5}Q4LQ5~O2Q60!s1%!sk&6>Q!{h$6Xf=!{h;!{`/6DQ!{S0Q6TQ1b!vR+Q!vC,Q!v>051!v>%!v8852!v815Q5_!v8,i!v8$MQ4Mfk!v8'M!v8-H!v8H!|>&Y!v86M!v8,M!v86Yf<!v8\h!v8F4!v8?5!v818Q5^!v8,n!v8$NQ4Nfg!v8'N!v8-I!v8H!#35%Z!v86N!v8,N!v86Zf;!v8\m!v8F7!v8?8!v81;Q5]!v8,u!v8$OQ4Ofc!v8'O!v8-J!v8H!#6+%[!v86O!v8,O!v86[f:!v8\t!v8F:!v8?;!v81>Q5\!v8,|!v8$PQ4Pf_!v8'P!v8-K!v8G!#8{&\!v86P!v8,P!v86\f9!v8\{!v8F=!v8?>!v81AQ5[!v8+!$Ja$4QQ4Qf[!v8'Q!v8-L!v8H!#;r%]!v86Q!v8,Q!v86]f8!v8[24!v8F@!v8?A!v81DQ5Z!v8,;!v8$RQ4RfW!v8'R!v8-M!v8H!#>i%^!v86R!v8,R!v86^f7!v8\:!v8FC!v8?D!v81GQ5Y!v8,?!v8$SQ4SfS!v8'S!v8-N!v8H!#A`%_!v86S!v8,S!v86_f6!v8\>!v8FF!v8?G!v81JQ5X!v8,D!v8$TQ4TfO!v8'T!v8-O!v8H!#DW%`!v86T!v8,T!v86`f5!v8\C!v8FI!v8?J!v81MQ5W!v8,H!v8$UQ4UfK!v8'U!v8-P!v8H!#GN%a!v86U!v8,U!v86af4!v8\G!v8FL!v8?M!v81PQ5V!v8,L!v8$VQ4VfG!v8'V!v8-Q!v8H!#JE%b!v86V!v8,V!v86bf3!v8\K!v8FO!v8?P!v81SQ5U!v8,P!v8$WQ4WfF!v8'W!v8-R!v8H!#M<%c!v86W!v8,W!v86cf2!v8\O!v8FR!v8?S!v81!#ac'g019J!#}M$?O2Q!$&X$1Mg01:ZQ6FQ4]Q4}O2S6dg01;8Q1!%xr&!t_%MQ6dO1O3!t;1TO4eg01;V!t=%O2O6!s$=g01<7S6e!se+2!#d2$~Q5aO3S6fO4eQ!sE+Hf|!#Ue]{Q3pO2O2!s>6s!s>:v!s>:y!s>:|!s>940!s>:3!s>:6!s>:9!s>:<!s>:?!s>:B!s>%!#UAUQ6fO4g01=D!wn$!xf${Q6SO3!t5$F!yt$!s/%!#hu%Q!#iP'!#j''!#j^'!#k9'!#kl'!#lG'!#lz'!#mU'!#n0'!#nc'!#o>+~!#iv+!s$=S6gf0O4!yf&{Q6SQ6g!yw,{!#\^d!yw9|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!yw:|!ywag!yw$>XS6h!#4A&Hf~Q2YO2S6iQ1NO3Q5efxQ1J!$A7%!sK$6iQ1MQ!#al$~!x4U6X!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!#_DYjQ4{O2O1!uo$O2S6keQ6keg01?3S6lQ6jf~Q2lg01@AS6m!#_G$@aS6nO2S6og01AoS6p!tR$nQ1LQ4{O4Q2mQ6oO1O3S6qO3eQ6l!vYZ!xg+}!{g:}!{g:}!{g:}!{g:}!{g:}!{g:}!{g:}!{g:}!{g:}!{g:}!{g:}!{g_f~Q6qO3Q6hQ1OQ3PQ3m!$Fq7!s%~!s%daO1S6r!$?b36s!s93!s$qS6tO1S6uO2S6v!$T;%!$3?&4KO2S6wQ3mQ4KQ!sJ%xO2S6y!sM01FO2S6zQ3mQ1F!sM&{O2S6|!sM'lQ!$?@$!wV%6t!tG%}O2S6~O2S70!sv1!y&'~!#h&&71O2S72Q3mQ71Q!s_$73O2S74!s_<!#eQ$75O2S76!s_$5!s_&7O2S78!s_<!#bx$79O2S7:!s_$9!s_&;O2S7<!s_<!#`G$7=O2S7>!s_$=!s_&?O2S7@!s_;!#]n%7AO2S7B!s_$A!s_&CO2S7D!s_<!#[=$7EO2S7F!s_$E!s_&GO2S7H!s_<!#Xd$7IO2S7J!s_$I!s_&KO2S7L!s_<!#V3$7MO2S7N!s_$M!s_&OO2S7P!s_<!#SZ$7QO2S7R!s_$Q!s_&SO2S7T!s_<!#Q%$7UO2S7V!s_$U!s_&WO2S7X!s_<!#NP$7YO2S7Z!s_$Y!s_&[O2S7\!s_<!#Kw$7]O2S7^!s_$]!s_&_O2S7`!#9F$7aO2S7bO2S7cO2S7dO2S7!s?$fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2Q6hQ3PQ6v!#Li$p-0Q!#|y?Q!#|t8Q!#|o966g01BOS7o!sE7f3O6S7pO7Q!#{M'6!#{MBi2>4__p!$$L$>S7q!u%&1OQ6?f1O2Q6A!#{0-!s+$>S7rf0Q!$YN'!$W06!$VF$Z!#4L37sO2!$P>$7tp,1SfGO3!#PV0!vWw7!$$KCC3S7uQ4JQ5s!$#V%7sO2O3Q65Q!$#l%9Q10Q3SO1O3S7v!$#f&7w!w7-!$$kAQ67!t'&6uO2S7x!sk&!wlC!wd%!wa+f1!wB%f0Q!vm+O2!$$'$6uO2!ww5f0Q3P!w57O4Q6hQ6yQ7n!s/$wQ6x!wI+!t?&!#A?$5gg01CVS7yg01DBS7z!vW%DkS7!$-r$XO2S7|Q!s?$Q!s:&VQ1WO1O2!s6'WO2O3S7}O3g01ETS7~!#>`$5g!#C`$!$3-&1F@S8!tL$!$34$2O2f!s=$^S81!#?6$4!xzZ!wj@!$-?%`O2Q65Q!$3V%!#UH%2S82!ww&Q!}8:4O6!}5/!~;R!s|;5O6S83!y}K64Q65Q!{3+82O3S84!z$+!~pE?4__x!#Y<$?!z8%i2@4__p!s:%@!y00!#6p%`f1O2f2!#?V$6Af4!$:G'1Rf2f3O2S85O!$:E/!z^-?!zd%!s+$@f0Q7tQ3h!$KB'!zv$CfGO6!#3/7!t]0!zj'Q7y!zG1YO2Q!zq'G<!s-&e!x[$\O2Q7|O3Q7}O3O3Q!zR9Q!zM%!zS/3O2f2Q!zN+f1Q!zZc83!ztX!x[%82g01HNQ!{,,\O2!{&'7O2S86!uV$65!sF'eO!{7+!|;]!$K?%!|@%86!|0B6O6O7O7!|4\!s}:7O6Q!#70L84Q67Q!#6},!#7#G?i2A4__x!#dQ$A!#7;%!{y$i2B4__p!s@%B!zS61Of!$k:$NQ1Rf1Q3cQ3\f2!#7^$!$bl3f2O2f4O!sE%1Of6!s^+!#8>0Q85!#8?0!|e7A!|k/!s+$Bf0Q3PQ3gQ3b!$cq+!|}48!#8w5|Q7m!s/$zQ6{!#=Bx!z1GEO2S87Q!$>Z-Q7pO7S88!#5{Mg01I1Q!#5}%7O3S89!#=#X!we$Ef0O!&G$$8:!#5R&@f1!t{&;!#=,:_p,2sp!$k&$O3S8<!#5;7Q!#AD~!#AD1Q5sQ65Q!#@q'O7S8=!|gJ9!|g2!#@fTf0!{F&S8>!{I$;!#@b=^!v[2?!zq570Q7lQ6hQ3lQ6!#nQ&7qQ!#FA$oQ3jfA!#EY~!#EY,6;!#DYW}!#7L'!vnIS8@!vq/6@!#DJ'}!vf7S8Af0Q3l!v$6!v`&4Q7k!s/$2Q73!v`3m!#N&'p+01A!#^<%S8BQ3nO2!sC2!#UU%8Cf@!w:7Q8@Q!t\%!|M$8BO2Q!sR5!td&8Q7j!s/$6Q77!tdDs!tG%D!td8!#VZ$8Ef?!tdGDO2Q!sR5!td&<Q7i!s/$:Q7;!tdDv!tG%F!td8!vg&Gf>!tdGFO2Q!sR5!td&@Q7h!s/$>Q7?!tdDy!tG%H!td8!#Xd$8If=!tdGHO2Q!sR5!td&DQ7g!s/$BQ7C!tdD|!tG%J!td7!#Yi%8Kf<!tdGJO2Q!sR5!td&HQ7f!s/$FQ7G!tdC!#eJ$S8L!td8!#Zn$8Mf;!tdGLO2Q!sR5!td&LQ7e!s/$JQ7K!tdD3!tG%N!td8!#[s$8Of:!tdGNO2Q!sR5!td&PQ7d!s/$NQ7O!tdD6!tG%P!td8!#\x$8Qf9!tdGPO2Q!sR5!td&TQ7c!s/$RQ7S!tdD9!tG%R!td8!#]}$8Sf8!tdGRO2Q!sR5!td&XQ7b!s/$VQ7W!tdD<!tG%T!td8!#_&$8Uf7!tdGTO2Q!sR5!td&\Q7a!s/$ZQ7[!tdD?!tG%V!td8!#`/$8Wf6!tdGVO2Q!sR5!td&`Q5!{T%^Q7_!tdD!yQ&X!td8!#a4$8Yf5!tdGXO2Q!sR5O4Q1JO4!s$A!#b^-g01ITS8ZQ4!tU$@!#sVT71!s/'5!s/'9!s/'=!s/'A!s/'E!s/'!$Ye&7!$XZ&7!$WO&7!$tM&7!#x&&7]!#w1X8[Q4xO2S8\!#KK%\Q6uO2!#n&18ZQ8[Q4yO2S8]!sO&]!sO>zO2S8^!sO&^!sO>|O2S8_!sO&_!#AU$!sO750O2S8`!sO&`!sO>3O2S8a!sO&a!sO>6O2S8b!sO&b!sO>9O2S8c!sO&c!sO><O2S8d!sO&d!sO>?O2S8e!sO&e!sO>BO2S8f!sO&f!sO>EO2S8g!sO&g!sO>HO2S8h!sO&h!sO>KO2S8i!sO&i!sO>NO2S8j!sO&j!sO>QO2S8k!sO&k!sO'5eO!%9w?O2S8leQ8leg01J^S8mQ8[Q2lQ6mg01KmS8nQ4JO2S8oQ6pQ!s4$Q4xQ6uO4S8pQ2lQ!s@0y!s@&q!s@4z!s@&r!s@4|Q6}O4S8s!s@350!s@&t!s@43!s@&u!s@46!s@&v!s@49!s@&w!s@4<!s@&x!s@4?!s@&y!s@4B!s@&z!s@4E!s@&{!s@4H!s@&|!s@4K!s@&}!s@4N!s@&~!s@4Q!s@%90Q2mQ8oO1S9!#4MCS92O2eQ8m!#6m\!#9'&f~!$'E9~!$'E9~!$'E9~!$'E9~!$'E9~!$'E9~!$'E9~!$'E9~!$'E9~!$'E9~!$'E9~!$4-_92!#ub$4!$p0+Q!%--$Q!%,q0Q1Wf0O8S93!~C%93Q1AQ6sO1S94!~$$95i2C1xpB112CQ1O!szG!#n4$!t#%6!t#&6Q!sw'7!sr%S98!suJX!sp%9!sp&9Q3f!sp%:!sp';!spJY!sp%<!sp&<!uc$rO1S9!#Hc$9>!sx'?!sxJZ!sx%!#U:$Q9@!u\+A!sp'B!spJ[!sp%C!sp&CQ1AQ19O1S9DO!$t^$!su$E!suJ\!su%F!su&F!tg+G!sp'H!#|g$9IO2S9JO2S9KO2S9LO2S9MO2!#kj$LLS9NQ4Zf0O2S9OQ95epB012CQ6hQ98Q9MQ4JQ9OQ97!s?/;Q9L!sg%Mj!sd&Q9:!sH/?Q9K!sH%O7!sH+>!sH/BQ9J!t''A!s?/EQ9I!sa%PU!ur6f0O7!sT-HQ!$|?$9Ng01R7!#e;$!t=%G!s|'!#E42!w&2g01SPS9P!#56%B!#56T8C!s/'!#DY&8!$wv&8!#Db&8!se'8!#Dk&8!$ur&8!#Dt&8!t:'8!#D}&8W!s/'Y!#D}X9Q!~c%3S9R!yC&R!yC&!~S99PQ9Q!~C-3S9S!s_&S!s_GX!sZ%!%/g%9T!~,&!sZ@Y!sZ%U!sZ&UQ!}g%!sZ@Z!sZ%V!sZ&V!tjG[!sZ%W!sZ&WQ!}3/!sZ:\!sZ%X!sZ&X!t61!#Ac2S9YeQ9Yeg01T[S9!#Ki&A!#;z\!#<a$!#`i$!sA9k!sA=p!sA=w!sA<!#[5$!sA97!sA==!sA=B!sA=F!sA=J!sA=N!sA=RO!#<F[!#Ad11WQ94!s=6!|%%!sB9XQ3f!s=6YQ9=!s=6Z!sk9[Q9D!s=6\!sT%!#C82S9[O2eQ!z&m3!yL=!#C+7!sA&v!sA=y!sA=|!sA<!#C87!sA&3!sA=6!sA=9!sA=<!sA=?!sA=!#CJ^[O2Q6hg01UjQ1Q!sw%9QQ6pg01W8S9\Q2jg01XD!%Ab&EO3S9]Q2oO4S9^O4S9_!#Zf%!#4^$2PO!%ie&1F!#un$9`!#ZS$5f!#q%^!#xDO!$%d&9!#pn%2!$d?$!#t`U!#x6+RQ8;!so%!#po5Q!#wzo!#w1J!u\+87O3S9aQ65Q!%:T'!u]Q>!w{&8;!w{$!wx$!u]7!#v|2!#:G'1RQ6FQ9Q!%4O$9b!vI&!s}&9b!s},O2eg01YPS9cQ9QQ9]O2eQ2jp-0g01Z[Q!z3$Q9^O3g01[8!zV-g01\B!sF-S9dO4Q!sm&dO2n010!s#$20101eQ9_eQ1JO4g01\_S9e!{I/2lQ6m!sr%O2S9fQ9^Q2mQ9fO1O3S9gO4eQ!sX-!#Bt\B!s/'D!s/'!sJ'8!%;Z&8!%;,&8!%:X&8!%:'&8!%9V&8!%W2&8!%V]&8!%V0&8X!~\Z!$\0$]np,2fxQ1Qg01_@S9hQ4lg01``S9iQ2lQ1>Q6nO1Q6UQ6nQ4}!#47$!s<151!s<84!s<87!s<8:!s<8=!s<8@!s<8C!s<8F!s<8I!s<8L!s<8O!s<8R!#6t$!s<&!wC?S9jQ6qQ92Q9gp+01!#Hw%!#;]TB!#;]<B!#;]<B!#;]<B!#;]<B!#;]<B!#;]<B!#;]<B!#;]<B!#;]<B!#;]<B!#;]<B!#;]QS9kQ4X!|$%Q2VQ2Wp!#mq$Xg01amQ4}Q2l!{d$`!#BV$!s4&!s=&g01c<Q4{g01dJQ1EO!{t&!sW&Y!sW,`Q1Z!s40[!s40\!s40]!s4+5!s/+4!sF,4b!sT/4c!s40d!s40e!s40f!s40g!s40h!s40i!tP,7!s/':!s/'=!s/'@!s/'C!s/'F!s/'I!s/'L!s/'O!s/'R!t6-t!tD0u!s40v!s40wO1Q2m!}%%3!s$aS9lQ2mg01eXS9mO1Q1VQ5Q!t<%8oQ!#gL'!#g;'!#g&'!#fq'!#f`'!#fO'!#f>'!#f,'!#et'!#ec'!#eR'!#eA'!#e0'!#dw'!#df'90!s/&!#J1-6}!#J1<!sB8X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=84a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=%9!~-d!s$CQ2lQ9\Q9]Q2mQ9\O1O3Q2m!#D5%9\O2!#3a$9!#7'&m!s%'n!#sQ$9nQ8nO2S9oQ6!s-$pQ6pQ!s4$!s/$nQ8!s/$!sV$!#MG$O4!%,f$5R!uo%!sYEK!sY+O!sYKG!sY+L!sYKC!sY+I!sYK>!sY+F!sYK:!sY+C!sYK4!sY+@!sYJ1{!sY+=!sYKt!sY+:!sYKm!sY+7!sYKh!sY+4!sYKb!sY+1!sYKT!sY'4!|k$mQ9p!#;a?9S9qQ6gQ5w!#{r$fdS9rQ5h!%+E$2S9s!t7$!s9+Q!sU$O4S9tO2Q1GQ9sg01h3Q1QQ9hQ4lQ5xQ9iQ9jg01i:Q2V!#Fj$g01jLQ4JQ9kO2Q9gO5Q!%,R&8Q9tO3dQ5yg01jlS9uQ16f0O1Q16f!&-1%1GQ16f2O1f1f0!%73'1_f3!$\1$_f3!&9k$S9v!%o:%!sI+2f1!sI%2f0O2!sc%16f3O1!sA$!&:F%S9wQ9v!sB&4O1!t$$!sB&g01kJf2!tJ%f0n20!#Pi&12!s-%0i2D2b!$^,$Di2E2b!$j?$Ei2F1n!s1$FQ!uO49wpB112D!s+$E!s+$Ff0Q1;Q2WQ1MQ2VO1S9xQ5wQ4JQ2V!w8%!#F['2WO!$4k&9xO2O3dO4i2G1HpB212Gf4f3!u'&L!&AX-g01knS9y!#Q|%D!#`&`C!#KK<C!#KK<C!#KK<C!#KK<C!#KK<C!#KK<C!#KK<C!#KK<C!#KK<C!#KK<C!#KK<C!#`&^S9zg01m9Q9qO1S9{!{k%OQ2iQ1GQ2jQ!'xd$1nCg01oQQ6qg020_O2Q9{!tC%oO3S9|Q!&C-,p+01!'H75!y8$21hS9}!#X>%BQ9zQ9qO4!&H&0!yS%!#M2$!'M92!%2s%9zg0232!u+&~O2O1g024:S:0Q9z!s_$g025G!sG%:1O3!&Hb%O2O!&DF,!&IV/!zw+E!zwaD!#o#<D!#o#<D!#o#<D!#o#<D!#o#<D!#o#<D!#o#<D!#o#<D!#o#<D!#o#<D!#o#<D!#o#^S:2Q!zm0!zB5G!zB8Q!z=+CQ:2!z=:E!z=&C!z=9:2Q!z3%Q:0Q:2!ss&!y|9!&PR<p+01F!t7&D!&PX6!s?,O!&P[8!ty%!&P^7!sA&!&Pa6!sA&!&Pd6!sA&!&Pg6!sA&!&Pj6!vP&!&Pm6!sA&!&Pp6!sA&!&Ps6!sA&!&Pv6!sA&!&Py6!sA&!&P|6!sA&!&Q#6!sA&!&Q&9p+01H!&[s^!#3a0G!#3a`F!#3a<F!#3a<F!#3a<F!#3a<F!#3a<F!#3a<F!#3a<F!#3a<F!#3a<F!#3a<F!#3a<F!#3a`3!#3aBI!#3aAEQ:3!#3a9G!~P&E!#3a93!#3a-3!ss&!#3a2!yk0H!ykaG!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yk=G!yka4Q9{f1!yk51H!#K&$!t4&J!yqBFQ:4!yq:H!yq&!'Z\11!yq'4!yq/4!ss&!yq1!#:L@J!t/&H!#:L:H!#:LBI!#:L<I!zF$S:5!#:O7I!zI$S:6!#:R7I!zL$S:7!#:U7I!zO$S:8!#:X7!'U+$S:9!#:[7!'T}$S::!#:^7!'Tv$S:;!#:a7!'To$S:<!#:d7!'Th$S:=!#:g7!'Ta$S:>!#:j7!'TZ$S:?!#:m7!'TV$S:@!#:p:L!#:p]!#3}'J!#3}Z:5!|m2:6!s737!s738!s739!s73:!s73;!s73<!s73=!s73>!s73?!s73@!~]ZQ9{f3!~Z86!~Z-M!~ZBI!wA&K!#8@`J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@<J!#8@`A!#7N9K!#6E%I!#6E04!#7N&A!#7N-A!sP%!#7N2!y_57!y_-N!y_BJ!y_&L!y_aK!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_=K!y_aB!y_:L!y_&!'e915!y_'B!y_/B!sP%!y_0!#>,@N!t,&L!#>,:L!#>,BM!#>,<M!#QS<M!#QS<M!#QS<M!#QS<M!#QS<M!#QS<M!#QS<M!#QS<M!#QS<M!#QS<M!#QS<M!#QS?Pf1O2S:C!#=dY!#3J19f1O2Q!st3!#3A/M!#3A%O!#3A`N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A<N!#3A`D!#3A9O!~:&M!~:18!#3A&D!#3A-D!sP%!#3A0!y'/N!y'&P!y'aO!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'=O!y'aE!y':P!y'&!'k{19!y''E!y'/E!sP%!y'-!#9D@R!t'&P!#9D:P!#9DBQ!#9D<Q!#PK%F!#9G7Q!#PK%G!#9J7Q!#PK%H!#9M7Q!#PK%I!#9P7Q!#PK%J!#9S7Q!#PK%K!#9V7!'gy$S:L!#9Y7!'gr$S:M!#9\7!'gk$S:N!#9_7!'gd$S:O!#9b7!'g]$S:P!#9e7!'gY$S:Q!#9h:T!#PK^!#37&!$gg&R!#PS[F!|#2:G!s73H!s73I!s73J!s73K!s73L!s73M!s73N!s73O!s73P!s73Q!}oZ!}l:S!|g&Q!|g1<!&%w'!sK%!#7@_R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@<R!#7@`R!#6`-R!xD%!#6`/!xk3T!xk&!'qX$S:S!xn+=Q1MQ3jO1S:T!sH,O3S:Uf0!$rL%!su%!s[3!yK+T!yKaS!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yK=S!yKaV!&jM$!yK%V!xZ&mQ9mO!yP?U!yP&S!yP&W!xs+>Q!yH%!s@%!#89&ef0O1Q:UQ!'CY$:TQ1<!s|5!$QK&T!s|&X!s|+?f0!s?,O!%b?$2!#>=%g026PS:Y!'CJ%O6!zX'!tc-!#>f'!te'g027\!#?W=W!tY&U!#?W:U!#?WBV!#?W<V!#?W%Z!#?W7V!#?W%[!#?W7V!#?W%\!#?W7V!#?W%]!#?W7V!#?W%^!#?W7V!#?W%_!#?W7V!#?W%`!#?W7V!#?W%a!#?W7V!#?W%b!#?W7V!#?W%c!#?W7V!#?W%d!#?W7V!#?W%e!#?W:Y!#?WXf?Q6h!y^'!zE-!xm+T!xm-!tA%!+dR$YO2S:f!,3}/:g!u/-s!tf&U!y4&S:h!sD-t!sD,!y7$iO3S:j!sG-u!sG,!y:$kO3S:l!sG-v!sG,!y=$mO3S:n!sG-w!sG,!y@$oO3S:p!sG-x!sG+!yC%qO3S:r!sG-y!sG,!yF$sO3S:t!sG-z!sG,!yI$uO3S:v!sG-{!sG,!yL$wO3S:x!sG-|!sG,!yO$yO3S:z!sG-}!sG,!yR${O3S:|!sG-~!sG,!yU$}O3S:~!sG,30!sG,RO2S;0O3S;1!y[01HfA!#dF,X!ya5S;2O2S;3O2S;4O2S;5O2S;6O2S;7O2S;8O2S;9O2S;:O2S;;O2S;<O2S;=O2S;>O2S;?O2f0Q6hQ:gQ;?g0286S;@Q1<Q!y]$!#<>+V!#Fl[iO2S;A!s:1kO2S;B!s:1mO2S;C!s:1oO2S;D!s:1qO2S;E!s:1sO2S;F!s:1uO2S;!'%f0:wO2S;!'%_0:yO2S;!'%X0:{O2S;J!s:1}O2S;K!s:0;0O2S;L!#;BX;Mg028TS;NQ9l!}q$!&W3&9`O1S;Of;Q2YO1Q5wQ1<Q;OO2O6!y2&:fQ;OO3Q5c!sA%!yF$GQ1<f0!~[/!#:G$g029^!u'$<Q1M!t/%!'[9$!$G'$1<!yk%Q1M!$y;&Q!$vT@!$v2?9aQ!'7V%!%rq$!$uz?!tN$!$HN$RQ1@f0!$tt$1EO2f!'66'f0!uH&!$uq/8Q!+m:$Y!sQ$6i2H1A!sA$H!{6$hQ;>Q!{1%2s!{1&;MQ!w4%1`!w4&:T!,-S$!w+':T!w+-2sQ:TO3!#>t/!}R,!sk$S;!&ez+!#>P&Q!#>K-!sV+@!sV$!s?%!x#&!sT%!x%/!~H%!#7C&;Q!s~%!tO&!sD%!+/v$S;R!xh$Qi2I2r!'>;$I!y@'R!t6&p+01SO6Q!tr$!&'>$H!v@-jQ;=!v@'t!v@4e!zN,;AO1S;S!,1]$!zN+S!vH/tQ;S!vH+1M!|B'Z!si%!vU1eO2S;T!vU/Q:ZQ:YQ:Z!vQ4eO2Q:Z!{P+!uy+!sj$U!vZ8e!#5}$!vW$!ty&UO2Q!t@$!u{5lQ;<!u{'u!u{4k!u{-BO1S;V!,4?$!u{+V!u{/uQ;V!u{6[!u{7kO2S;W!u{1[!u{$[!u{4kO2Q:[!u{5!sj$X!u{8k!u{5XO2Q!t@$!u{5nQ;;!u{'v!u{4p!u{-CO1S;Y!,6|$!u{+Y!u{/vQ;Y!u{6\!u{13;!uq1\!uq$\!uq-31Q:\!uj5pO2S;Z!uj8p!uj5ZO2!t9%!uj5pQ;:!uj'w!uj4w!uj-DO1S;[!,9P$!uj+[!uj/wQ;[!uj6]!uj2<!uj1]!uj$]!uj/2Q:]!uj5wO2S;\!uj8w!uj5\O2!t9%!uj5rQ;9!uj'x!uj3!#Q;$!uj&EO1S;]!,;|$!uj+]!uj/xQ;]!uj6^!uj2=!uj1^!uj$^!uj/3Q:^!uj421O2S;^!uj7!#uf$!uj1^O2!t9%!uj5tQ;8!uj'y!uj47!uj-FO1S;_!,>P$!uj+_!uj/yQ;_!uj6_!uj2>!uj1_!uj$_!uj/4Q:_!uj57O2S;`!uj87!uj5`O2!t9%!uj5vQ;7!uj'z!uj4=!uj-GO1S;a!,@|$!uj+a!uj/zQ;a!uj6`!uj2?!uj1`!uj$`!uj/5Q:`!uj5=O2S;b!uj8=!uj5bO2!t9%!uj5xQ;6!uj'{!uj4B!uj-HO1S;c!,CP$!uj+c!uj/{Q;c!uj6a!uj2@!uj1a!uj$!#>5-36Q:a!uj5BO2S;d!uj8B!uj5dO2!t9%!uj5zQ;5!uj'|!uj4F!uj-IO1S;e!,E|$!uj+e!uj/|Q;e!uj6b!uj2A!uj1b!uj$b!uj/7Q:b!uj5FO2S;f!uj8F!uj5fO2!t9%!uj5|Q;4!uj'}!uj4J!uj-JO1S;g!,HP$!uj+g!uj/}Q;g!uj6c!uj2B!uj1c!uj$c!uj/8Q:c!uj5JO2S;h!uj8J!uj5hO2!t9%!uj5~Q;3!uj'~!uj4N!uj-KO1S;i!,J|$!uj+i!uj/~Q;i!uj6d!uj2C!uj1d!uj$d!uj/9Q:d!uj5NO2S;j!uj8N!uj5jO2!t9%!uj4;1Q;2!uj&30!uj4R!uj-LO1S;k!,MP$!uj+k!uj-30Q;k!uj6e!uj2D!uj1e!uj$e!uj/:Q:e!uj5RO2S;l!uj8R!uj5lO2!t9%!uj12iQ2pf9f1g02:;f1Q2nQ2nQ5yf0O5O2i2J2Hr!sp$J!s+$0O4!s$Ai2K3Hms!t,$Ki2L4__rc!s4$L!sg$Ki2M4Hinv!s4$Mf1f0O2n211100001012!s/$0!#k7$Gi2N3Hf!tP%N!sSEO2H!,a:$O!sRC!s+$1!sL'0!sL-12C000i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hfb!s3$Ri2S3Hv!s3%Si2T5Hpin!us%Ti2U4Hsc0!s4$Ui2V3Hs!v$%Vi2W3U!#QO%Wi2X3U2!w]%Xi2Y3U25!s3$Yi2Z3U24!s3$Zi2[3U2!&$&$[i2\3U2!'/7$\i2]3U2!#Q]$]i2^3U2!tC%^i2_3U19!s3$_i2`3U1!#Rf$`i2a2U!s?%ai2b2U!s>%bi2c2U!sq%ci2d2C!s2%di2e4Htt'!s4$ei2f5Hre!s5&fi2g4Hsp!s4%gi2h2_H!v~$hi2i3HS'!s3$i!w37!wY%i2j3HL!sf%ji2k3C2!%du$ki2l3C26!s3$l!xnEm3C25!s3$m!sSEn3C24!s3$n!sSEo3C2!|a%o!sSEp3C2!#e'$p!sSEq3C2!$yZ$q!sSEr3C2!s3%r!sSEs3C1!#X@$s!sSEt3C18!s3$t!sSEu2C!t#%u!sREv2C!s~%v!}JHd!sL=i2w2P!vv%wi2x2P!vU%xi2y2MF!s2$yi2z2H!s2%zi2{1m!s1${i2|5regs!t8%|i2}4reg!']~$}o").
Qed.

Goal True. idtac "epi_blk OK". exact I. Qed.

(* [comment removed for export] *)
Lemma FRM_keep : forall m1 m regs0, agree_out GB m1 m -> (S + dsl_SIZE <= SP \/ SP + 144 <= S) -> FRM m1 regs0 -> FRM m regs0.
Proof using Hsp.
  intros m1 m regs0 HAG Hapart HF. pose proof Hsp as Hsp'.
  assert (K : forall a v, cell DPImg.psegs m1 a 8 v -> SP + 40 <= a /\ a + 8 <= SP + 144 -> cell DPImg.psegs m a 8 v).
  { intros a v Hc Ha. apply (cell_agree_out DPImg.psegs GB m1 m a 8 v HAG); [| lia | cbn; lia | exact Hc].
    intros x Hx [H|[H|[H|[]]]]; cbn in H; unfold dsl_SIZE in *; lia. }
  unfold BuildTree6_1p.FRM in HF |- *.
  repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- cell _ _ ?a 8 _ =>
      apply K; [ (repeat match type of HF with _ /\ _ => let X := fresh in destruct HF as [X HF]; try exact X end); try exact HF | lia ] end.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac frs Hfrs Hr :=
  lazymatch Hfrs with
  | ?H :: ?rest => rewrite (H _ ltac:(eapply reg_in_sub; [|exact Hr]; reflexivity)); frs rest Hr
  | _ => idtac
  end.

Theorem build_tree_run : forall regs,
  memset_run6p ->
  GenBitlenModel.bt_safe ds t ->
  getr regs 10 = zw S -> getr regs 11 = zw (S + dsc_off t) -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_build_tree) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ BRm m' (build_tree ds t)
    /\ trees_rod_clear6p m'
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r BT_CLOB = false -> getr R r = getr regs r).
Proof using HBR0 HLb Hret Hsp.
  intros regs MEMSET HSAFE P10 P11 P2 P1.
  pose proof elems_range as He. pose proof tsize_elems as Hte. pose proof Htt as Htt'. pose proof (BuildTree6_6p.ml_range t) as Hml.
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  assert (Hapart : S + dsl_SIZE <= SP \/ SP + 144 <= S) by (unfold dsl_SIZE; lia).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & HTL & _).
  pose proof (tree_lens_fc ds t HTL) as LFC0. pose proof (tree_lens_dl ds t HTL) as LDL0.
  pose proof HTL as (_ & _ & _ & _ & _ & _ & LBC0 & LHP0 & LDP0).
  (* [comment removed for export] *)
  unfold GenBitlenModel.bt_safe in HSAFE. cbv zeta in HSAFE.
  destruct HSAFE as (RFC0 & ROL0 & RSL0 & HS1).
  assert (E0 : set_heap_max (set_heap_len ds 0) HEAP_SIZE = X0).
  { unfold BuildTree6_1p.X0. rewrite <- (bt_upd_self ds t) at 1. rewrite bt_set_heap_len, bt_set_heap_max. reflexivity. }
  rewrite E0 in HS1. unfold BuildTree6_1p.X0 in HS1.
  (* [comment removed for export] *)
  destruct (BuildTree6_1p.pro_blk _ _ _ _ _ _ _ _ _ t HH regs P10 P11 P2 P1) as (R0 & m1 & Hms0 & HC0 & HR0 & HFRM & HM1 & Hfr0).
  (* [comment removed for export] *)
  destruct (BuildTree6_1p.l1_loop _ _ _ _ _ _ _ _ _ _ HH (tree_fc ds t) (ds_bl_count ds) 573 (ds_opt_len ds) (ds_static_len ds) (max_code ds t) RFC0
              (Z.to_nat E) 0 R0 m1 m1 (tree_dl ds t) (ds_heap ds) 0 (ds_depth ds) (-1)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; split; reflexivity) LDL0 LHP0 LDP0 HC0 HR0)
    as (R1 & m2 & DL1 & HP1 & HL1 & DP1 & mc1 & E1 & Hms1 & HC1 & HR1 & Hhl1 & LDL1 & LHP1 & LDP1 & Hinv1 & Hfr1).
  unfold BuildTree6_1p.L1 in E1. rewrite Z.sub_0_r in E1.
  rewrite E1 in HS1. cbv beta iota in HS1.
  (* [comment removed for export] *)
  destruct (BuildTree6_2p.c_phase _ _ _ _ _ _ _ _ _ _ HH R1 m1 m2 DL1 HP1 HL1 DP1 mc1 HC1 Hhl1 Hinv1 RFC0 LFC0 LHP1 LDP1 ROL0 RSL0 HR1)
    as (R2 & m3 & FC2 & HP2 & HL2 & DP2 & OL2 & SL2 & mc2 & E2 & Hms2 & HC2 & HR2 & Hhl2 & Hmc2 & LFC2 & LHP2 & LDP2 & ROL2 & RSL2 & Hfr2).
  unfold BuildTree6_2p.L2 in E2. rewrite E2 in HS1. cbv beta iota zeta in HS1.
  rewrite (bt_set_max_code ds t) in HS1. rewrite !(bt_heap_len ds t) in HS1.
  destruct HS1 as (Hheap3 & Hdepth3 & Hfreq3 & HS4).
  assert (PQ2 : BuildTree6_3p.PQ t HL2 HP2).
  { intros i Hi. pose proof (Hheap3 i Hi) as X. rewrite bt_heap_get in X. exact X. }
  assert (RDP2 : forall i, 0 <= i < 573 -> 0 <= arr_get DP2 i < 256).
  { intros i Hi. pose proof (Hdepth3 i Hi) as X. rewrite bt_depth_get in X. exact X. }
  assert (RFC2 : forall i, 0 <= i < tsize t -> 0 <= arr_get FC2 i < 65536).
  { intros i Hi. pose proof (Hfreq3 i Hi) as X. rewrite bt_Freq in X. exact X. }
  (* [comment removed for export] *)
  assert (Hhl2' : 2 <= HL2 <= 572) by lia. assert (Hmc2' : 0 <= mc2 < 600) by lia.
  destruct (BuildTree6_3p.d_pro _ _ _ _ _ _ _ _ _ _ HH FC2 DL1 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2 RFC2 Hhl2' LFC2 Hmc2'
              R2 m1 m3 HP2 (max_code ds t) HC2 PQ2 LHP2 HR2)
    as (R3 & m4 & Hms3 & HD3 & HO3 & Hfr3).
  assert (Hdiv : 1 <= HL2 / 2 /\ HL2 / 2 * 2 <= HL2) by (pose proof (Z.div_mod HL2 2 ltac:(lia)); pose proof (Z.mod_pos_bound HL2 2 ltac:(lia)); lia).
  destruct (BuildTree6_3p.outer3 _ _ _ _ _ _ _ _ _ _ HH FC2 DL1 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2 RFC2 RDP2 Hhl2' LFC2 LDP2 Hmc2'
              (Z.to_nat (HL2 / 2)) (HL2 / 2) R3 m1 m4 HP2 ltac:(lia) HD3 HO3 ltac:(lia) ltac:(lia))
    as (R4 & m5 & HP4 & E4 & Hms4 & HD4 & HO4 & Hfr4).
  unfold BuildTree6_3p.L3 in E4. rewrite E4 in HS4.
  (* [comment removed for export] *)
  destruct HD4 as (HC4 & PQ4 & LHP4).
  destruct (BuildTree6_4p.e0_blk _ _ _ _ _ _ _ _ _ _ HH (ds_bl_count ds) OL2 SL2 mc2 Hmc2' R4 m1 m5 FC2 DL1 HP4 HL2 573 DP2
              HC4 (conj PQ4 LHP4) (conj RFC2 (conj RDP2 (conj LFC2 LDP2))) LDL1 Hhl2' HO4)
    as (R5 & m6 & Hms5 & HE5 & HR5 & Hfr5).
  destruct (BuildTree6_5bp.e_loop _ _ _ _ _ _ _ _ _ _ HH (ds_bl_count ds) OL2 SL2 mc2 Hmc2' 573%nat R5 m1 m6 FC2 DL1 HP4 HL2 573 DP2 E
              HE5 HR5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R6p & m7 & FC5 & DL5 & HP5 & K & DP5 & E5 & Hms6 & HE6 & HR6 & HK & Hfr6).
  rewrite E5 in HS4.
  rewrite !(bt_heap_max ds t), !(bt_set_heap_max ds t), !(bt_heap_max ds t) in HS4. unfold SMALLEST in HS4.
  rewrite !(bt_heap_get ds t), !(bt_heap_set ds t) in HS4.
  destruct HE6 as (HC6 & (PQ6 & LHP6) & (RFC6 & RDP6 & LFC6 & LDP6) & LDL6 & C0_6).
  assert (Rh1 : 0 <= arr_get HP5 1 < tsize t) by (apply PQ6; lia).
  rewrite !(bt_heap_max ds t) in HS4.
  destruct HS4 as (PQH & RDL5 & HS8).
  rewrite !(bt_tree_dl ds t) in RDL5.
  rewrite !(bt_bl_count ds t), !(bt_set_bl_count ds t) in HS8. change (MAX_BITS + 1) with 16 in HS8.
  rewrite !(bt_heap_max ds t), !(bt_heap_get ds t) in HS8.
  rewrite (arr_get_set HP5 (K - 1) (K - 1)) in HS8. unfold arr_inb in HS8. rewrite LHP6 in HS8.
  replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true in HS8
    by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia).
  rewrite !(bt_set_Len ds t) in HS8. rewrite !(bt_heap_max ds t) in HS8. replace (K - 1 + 1) with K in HS8 by lia.
  destruct HS8 as (HOK1 & HS10).
  (* [comment removed for export] *)
  assert (HK' : 1 <= K <= 573) by lia.
  assert (PQH' : forall h, K <= h < 573 -> 0 <= arr_get (arr_set HP5 (K - 1) (arr_get HP5 1)) h < tsize t).
  { intros h Hh. pose proof (PQH h ltac:(unfold HEAP_SIZE, L_CODES, LITERALS, LENGTH_CODES; lia)) as X. rewrite bt_heap_get in X. exact X. }
  set (HP' := arr_set HP5 (K - 1) (arr_get HP5 1)) in *.
  destruct (BuildTree6_6p.f1_blk _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K RFC6 LFC6 Hmc2 HK' PQH' R6p m1 m7 DL5 HP5 (ds_bl_count ds) OL2 SL2
              HC6 ltac:(lia) LHP6 C0_6 HR6)
    as (R7 & m8 & Hms7 & HC7 & HX7 & C0_7 & Hfr7).
  destruct (BuildTree6_6p.call_memset _ _ _ _ _ _ _ _ _ _ HH FC5 DP5 mc2 K R7 m1 m8 DL5 HP' (ds_bl_count ds) OL2 SL2 MEMSET HC7 LBC0 HX7)
    as (R8 & m9 & Hms8 & HC8 & HX8 & CELLS8 & Hfr8).
  pose proof (CELLS8 _ _ _ C0_7 ltac:(lia) ltac:(cbn; lia)) as C0_8.
  assert (Rh1' : 0 <= arr_get HP' (K - 1) < tsize t).
  { subst HP'. rewrite arr_get_set. unfold arr_inb. rewrite LHP6.
    replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true
      by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia). exact Rh1. }
  destruct (BuildTree6_6p.f2_blk _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K RFC6 LFC6 Hmc2 HK' PQH' R8 m1 m9 DL5 (arr_fill (ds_bl_count ds) 0 16 0) OL2 SL2
              HC8 ltac:(lia) C0_8 HX8 Rh1')
    as (R9 & m10 & Hms9 & HC9 & HR9 & C0_9 & Hfr9).
  replace (572 <? K) with false in Hms9, HR9 by (symmetry; apply Z.ltb_ge; lia).
  assert (Eh1 : arr_get HP' (K - 1) = arr_get HP5 1).
  { subst HP'. rewrite arr_get_set. unfold arr_inb. rewrite LHP6.
    replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true
      by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia). reflexivity. }
  rewrite Eh1 in HC9.
  set (DL' := arr_set DL5 (arr_get HP5 1) (wrap16 0)) in *. set (BC' := arr_fill (ds_bl_count ds) 0 16 0) in *.
  assert (GI0 : BuildTree6_6p.GI F mem0 S p PBL ds sp t FC5 HP' DP5 mc2 K m1 m10 DL' BC' OL2 SL2).
  { split; [exact HC9|]. split.
    { intros i Hi. subst DL'. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range' 0); lia | apply RDL5; exact Hi]. }
    split; [subst DL'; rewrite arr_len_set; exact LDL6|]. split.
    { intros i Hi. subst BC'. rewrite arr_get_fill. unfold arr_inb. rewrite LBC0.
      replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true
        by (symmetry; rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      lia. }
    split; [subst BC'; rewrite arr_len_fill; exact LBC0|]. split; [exact ROL2|]. split; [exact RSL2 | exact C0_9]. }
  (* [comment removed for export] *)
  destruct (BuildTree6_6p.g_loop _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K RFC6 LFC6 Hmc2 HK' PQH' 573%nat K R9 m1 m10 DL' BC' OL2 SL2 0
              ltac:(lia) GI0 ltac:(lia) ltac:(lia) HOK1 HR9)
    as (R10 & m11 & DL7 & BC7 & OL7 & SL7 & ovf & E7 & Hms10 & GI7 & HR10 & Hovf & Hfr10).
  rewrite E7 in HS10. cbv beta iota in HS10. destruct HS10 as [HOK23 HLEN].
  (* [comment removed for export] *)
  assert (EGB0 : gen_bitlen (U FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2) t
               = (if ovf =? 0 then U FC5 DL7 HP' 1 (K - 1) DP5 BC7 OL7 SL7 mc2
                  else gen_bitlen_loop3 (Z.to_nat ML) (gen_bitlen_loop2 573%nat (U FC5 DL7 HP' 1 (K - 1) DP5 BC7 OL7 SL7 mc2) ML ovf) t mc2 ML HEAP_SIZE)).
  { unfold gen_bitlen. rewrite !(bt_max_code ds t), !(bt_bl_count ds t), !(bt_set_bl_count ds t). change (MAX_BITS + 1) with 16.
    rewrite !(bt_heap_max ds t), !(bt_heap_get ds t). fold BC'. rewrite Eh1.
    rewrite !(bt_set_Len ds t), !(bt_heap_max ds t). replace (K - 1 + 1) with K by lia. fold DL'.
    rewrite E7. reflexivity. }
  (* [comment removed for export] *)
  pose proof GI7 as (HC11 & RDL7 & LDL7 & RBC7 & LBC7 & ROL7 & RSL7 & C0_11).
  destruct (BuildTree6_7p.h1_setup _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K Hmc2 HK' R10 m1 m11 DL7 BC7 OL7 SL7 ovf GI7 ltac:(lia) HR10)
    as (R11 & Hms11 & HR11 & Hfr11).
  assert (HPH : exists R12 m12 DL8 BC8 OL8,
            gen_bitlen (U FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2) t = U FC5 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2
            /\ msteps DPImg.psegs (mkst R11 (if ovf =? 0 then ((waddr! (AddrP.f_build_tree + 0x728)) : word) else ((waddr! (AddrP.f_build_tree + 0x65c)) : word)) m11 s6p_rom) (mkst R12 ((waddr! (AddrP.f_build_tree + 0x728)) : word) m12 s6p_rom)
            /\ BuildTree6_6p.GI F mem0 S p PBL ds sp t FC5 HP' DP5 mc2 K m1 m12 DL8 BC8 OL8 SL7
            /\ BuildTree6_8p.GCREGS S sp t mc2 R12
            /\ (forall r : reg, reg_in r CLOBI = false -> getr R12 r = getr R11 r)).
  { rewrite EGB0. destruct (Z.eqb_spec ovf 0) as [Co|Co].
    - exists R11, m11, DL7, BC7, OL7. split; [reflexivity|]. split; [apply mst_refl|]. split; [exact GI7|].
      split; [| intros r _; reflexivity].
      destruct HR11 as (_ & _ & _ & _ & _ & _ & Q8 & _ & _ & Q19 & Q18 & Q2). unfold BuildTree6_8p.GCREGS. repeat split; assumption.
    - specialize (HOK23 Co). destruct HOK23 as [HOK2 HOK3].
      destruct (BuildTree6_7p.h1_loop _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K Hmc2 HK' 573%nat R11 m1 m11 DL7 BC7 OL7 SL7 ovf
                  ltac:(lia) GI7 ltac:(lia) HOK2 HR11)
        as (R12 & m12 & BC8 & E12 & Hms12 & GI12 & HR12 & Hfr12).
      rewrite E12 in HOK3 |- *.
      pose proof GI12 as (HC12 & _ & _ & RBC8 & LBC8 & _).
      destruct (BuildTree6_8p.h2_entry _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K BC8 SL7 RFC6 LFC6 Hmc2 HK' R12 m1 m12 DL7 OL7 GI12 HR12)
        as (R13 & Hms13 & HR13 & Hfr13).
      destruct (BuildTree6_8p.h2_loop _ _ _ _ _ _ _ _ _ _ HH FC5 HP' DP5 mc2 K BC8 SL7 RFC6 LFC6 Hmc2 HK' (Z.to_nat ML) ML R13 m1 m12 DL7 OL7 573
                  ltac:(lia) GI12 ltac:(lia) ltac:(lia) HOK3 HR13)
        as (R14 & m14 & DL8 & OL8 & E14 & Hms14 & GI14 & HC14 & Hfr14).
      exists R14, m14, DL8, BC8, OL8. split; [exact E14|].
      split; [eapply msteps_trans; [exact Hms12|]; eapply msteps_trans; [exact Hms13 | exact Hms14]|].
      split; [exact GI14|]. split; [exact HC14|].
      intros r Hr. rewrite (Hfr14 r Hr), (Hfr13 r Hr). exact (Hfr12 r Hr). }
  clear HR11. destruct HPH as (R12 & m12 & DL8 & BC8 & OL8 & EGB & Hms12 & GI12 & HC12 & Hfr12).
  (* [comment removed for export] *)
  assert (HLEN' : forall i, 0 <= i <= mc2 -> 0 <= arr_get DL8 i <= 15).
  { intros i Hi. pose proof (HLEN i Hi) as X. rewrite EGB, bt_Len in X. exact X. }
  pose proof GI12 as (HCg & RDL8 & LDL8 & RBC8 & LBC8 & _).
  destruct (BuildTree6_9p.i_phase _ _ _ _ _ _ _ _ _ _ HH DL8 HP' (K - 1) DP5 BC8 OL8 SL7 mc2 Hmc2 RBC8 RDL8 LDL8 HLEN' R12 m1 m12 FC5 HCg HC12)
    as (R15 & m15 & FC9 & E15 & Hms15 & HC15 & Q2 & Hfr15).
  (* [comment removed for export] *)
  destruct HC15 as (HB15 & HRC15 & HAG15 & MF15).
  destruct (epi_blk R15 regs m15 (FRM_keep m1 m15 regs HAG15 Hapart HFRM) MF15 P1 Q2)
    as (R16 & Hms16 & W2 & W1 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & Hfr16).
  exists R16, m15. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|].
    eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7|]. eapply msteps_trans; [exact Hms8|].
    eapply msteps_trans; [exact Hms9|]. eapply msteps_trans; [exact Hms10|]. eapply msteps_trans; [exact Hms11|].
    eapply msteps_trans; [exact Hms12|]. eapply msteps_trans; [exact Hms15 | exact Hms16]. }
  split.
  { (* [comment removed for export] *)
    replace (build_tree ds t) with (U FC9 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2); [exact HB15|].
    symmetry. unfold build_tree. rewrite E0. unfold BuildTree6_1p.X0. rewrite E1. cbv beta iota.
    rewrite E2. cbv beta iota. rewrite (bt_set_max_code ds t), !(bt_heap_len ds t), E4, E5.
    rewrite !(bt_heap_max ds t), !(bt_set_heap_max ds t), !(bt_heap_max ds t). unfold SMALLEST.
    rewrite !(bt_heap_get ds t), !(bt_heap_set ds t). fold HP'. rewrite EGB. exact E15. }
  split; [exact HRC15|].
  split; [rewrite W2, P2; reflexivity|].
  apply (frame_fix R16 regs 1%bv); [exact W1|].
  apply (frame_fix R16 regs 2%bv); [rewrite W2, P2; reflexivity|].
  apply (frame_fix R16 regs 8%bv); [exact W8|]. apply (frame_fix R16 regs 9%bv); [exact W9|].
  apply (frame_fix R16 regs 18%bv); [exact W18|]. apply (frame_fix R16 regs 19%bv); [exact W19|].
  apply (frame_fix R16 regs 20%bv); [exact W20|]. apply (frame_fix R16 regs 21%bv); [exact W21|].
  apply (frame_fix R16 regs 22%bv); [exact W22|]. apply (frame_fix R16 regs 23%bv); [exact W23|].
  apply (frame_fix R16 regs 24%bv); [exact W24|]. apply (frame_fix R16 regs 25%bv); [exact W25|].
  apply (frame_fix R16 regs 26%bv); [exact W26|]. apply (frame_fix R16 regs 27%bv); [exact W27|].
  intros r Hr.
  rewrite (Hfr16 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr15 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr12 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr11 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr10 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr9 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr8 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Goal True. idtac "build_tree_run OK". exact I. Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem build_tree_run6p_ok : build_tree_run6p GenBitlenModel.bt_safe.
Proof.
  unfold build_tree_run6p.
  intros F mem0 mem S p PBL ds ra sp t regs MEMSET HL HFS Hret HBR HRC HSAFE Hcf P10 P11 P2 P1.
  replace (zw A6P_BUILD_TREE) with ((waddr! AddrP.f_build_tree) : word) by (apply bv_eq; vm_compute; reflexivity).
  exact (build_tree_run F mem0 mem S p PBL ds ra sp t
           {| bth_ret := Hret; bth_L := HL; bth_FS := HFS; bth_fr := Hcf; bth_br := HBR; bth_rod := HRC |}
           regs MEMSET HSAFE P10 P11 P2 P1).
Qed.
End FXG.
