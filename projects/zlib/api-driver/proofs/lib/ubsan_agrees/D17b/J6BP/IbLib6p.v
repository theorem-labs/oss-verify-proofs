(* ZIB_P, P-CTX (g-residue): the P twin of            (       ), the patterns every inflateBack arm shares on the plain
   image: in()'s refusal exits and the walk's memory across PULL, the in() store and the arms' state writes.  First cut
   by                  (names, frame 240 / next at FR + 128, ibframe_agree for the frame cells), then by hand: P has
   two in() refusal stubs (+0xf08, and +0xf98 for arms that spilled strm to 0(sp)), both setting have = 0 too. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require SymExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import IbCtx6p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbLib6p () := KReplay.lz_vm "#$9_C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b4J6BP7IbCtx6p4ibstI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00I!vTh5IBMEM!t<45Logic2eq00!wdW8ZlibSpec6zmodel<InflateState7ir_have!t#t3w_r!s{g7InfBack3b_wC9!svU7DslSpec8ZArmsGen7ib_instI!ssg8ib_outst!zk@Z01!v%riK!zO<prod01!zo=bool!t|/!sF82C!zA73notK!{pA1!{pjibctx00K!vUp!tn$!vWA0!woo6refill!w2B!y2so!#7ih6bc_INPC8!|5VCatExec6wbytes!}mW2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!uhi5bc_CP!}~@!#9FG1C4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!vL$!yD<3nat!tO/!sE71!vE=sub!vEmsp!sri8IB_FRAME!u-<6moduloC!#>l?;bv_unsigned!zoW8PropExec4getr!vEmR0K!#@tC1K!#6i64True!#4\3!#7,%and00!vP<2le!sB>t!y8=pow!uqmZP!#Dxibc_S!sqmW!uXmWN!#C-8or!#9<X!#7%:N!ssmNIN!uvm!tg^3J6P9InflRod6p;rod6p_clear!#8zY6MemRel4cell!td\2DP5DPImg5psegs!#=,f!#H:1s_mod!#H:w!t|ylast!t#t8is_wsize!t$yhave!y\a5cell!voh6ZIface7arr_ge!viu9is_wind!#7_X!#P#Cnex!xmwc_input!{mwc!w|ozlengthC!#BP;snd!sC=fst!#Qfg9ibo_total!sumcalls!suh;ibo_stopped!swh5ibo_h!x5n;arr_of_li!#4zX!#;C4;ib_msg_addr!{'t6ic_msg!|'uLE!#>:i:ib_codept!utu:is_lenc!#;lv;is_dist!t'x!u/&bits!u/|bitsI!#86s!x9&!#Ybh!t%91!#>$wcodes!{9i7ibfram!#>va6mappe!#W3i6ibarrs!#_n78eq_ind_r!#PI72eq01!s^86!s^%C4!#Oh%5Lists4List2In!u-i8ib_saved!#T`@7Z_to_bvI!#R[<!#ict3BAD!s{t4TYP!#We<3opp!#8rtSTORED!#;km9arr_slic!#5pg!#bk&7rest_inK!yph!#p+%1!zf\!#Q+08ROD6P_LO!svqHI!#`0;!#sT&2!#3m`=!#e+$_insideI!~''9micromega:ZM!s1';!zM%!t2$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#kl<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#f`<!ur%!t8J3!t8E3!wK<8B!uq&C!yt@CZ!sT$Checker_sou!#9S,!sX8=!sX0C!z0<4f!xs?3nat!#d/=6of_nat!uwE7!#N|;6!#Oa%!#oc]D!si%_!#lKH!#v<$2K!v\@!~+02!xvD5Psatz06!sOK!tLO1!#3R?3!sD@!}TG5!sJF3!sJF7!#?G75False!#3M7!y924!#7R`@cell_write_oth!{Y89SatDivModCZ_mod_nonneg!s,&!{L<>pow_pos!sNC:pow!sJ&!vNF6!ufaAcells!ug/!w%E5!#As<mul!#YW<app!s`<7add_0_l!sGC!#h>a?!xM-sameK!#qe;!#rD82or!$&I99!z`$_ind!#P]ucset!#_j%!tJ77f_equal!#5TWStoreOk<!#@3%grow!#Nci=!#M$$_!t$%".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** in() answered 0 (          , exits): have = 0 (s4), s0 = 0, next = Z_NULL, ret = Z_BUF_ERROR (s9), then inf_leave.
    +0xf08 keeps s1 (strm); +0xf98 first reloads s1 from the arm's spill at FR + 0. *)
Definition ifl_C : cfg := CFG [] [] [] [pcb_leave] [].

Lemma in_fail_run : forall (M : word -> option byte) (R : bvmap 5 word) (FR : Z),
  getr R 2 = zw FR -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
                (mkst R' (zw pcb_leave) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 0)) s6p_rom)
    /\ getr R' 21 = zw 0 /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-5)
    /\ (forall q, reg_in q [8; 21; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR H2 HFR HFRa WF.
  unfold pcb_leave. symex_pc_lit.
  symex DPImg.psegs ifl_C 10%nat (@nil bool) (@nil (option expr)) [(2, EVar 32%nat)] [(32%nat, 2^63)]
    NoRegions [FR] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
Qed.

(* zlib 1.4 (                 , STATEMENT EDIT, read off the 1.4 code +0xf20 .. +0xf38): the arms that use s11 and s1
   as temporaries spill strm to 8(sp) and out to 16(sp) (1.3.1: strm alone, to 0(sp)); this exit reloads both:
   `li s5,0 ; li s0,0 ; sd zero,128(sp) ; li s9,-5 ; ld s11,8(sp) ; ld s1,16(sp) ; j inf_leave` *)
Lemma in_fail_s1_run : forall (M : word -> option byte) (R : bvmap 5 word) (FR zp outp : Z),
  getr R 2 = zw FR -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= zp < 2 ^ 64 -> 0 <= outp < 2 ^ 64 ->
  cell DPImg.psegs M (FR + 8) 8 zp -> cell DPImg.psegs M (FR + 16) 8 outp ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw (addr! (AddrP.f_inflateBack + 0xf20))) M s6p_rom)
                (mkst R' (zw pcb_leave) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 0)) s6p_rom)
    /\ getr R' 21 = zw 0 /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-5) /\ getr R' 27 = zw zp /\ getr R' 9 = zw outp
    /\ (forall q, reg_in q [8; 9; 21; 25; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR zp outp H2 HFR HFRa Hzp Hop C8 C16 WF.
  unfold pcb_leave. symex_pc_lit.
  symex DPImg.psegs ifl_C 12%nat (@nil bool) [RVal (EVar 33%nat); RVal (EVar 34%nat)] [(2, EVar 32%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 2^64)]
    NoRegions [FR; zp; outp] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xf20))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_FAILS1" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (9%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
Qed.

(* zlib 1.4 (                 , NEW, the 1.4 code +0xf54 .. +0xf68): the exit of the arm that spilled out alone:
   `li s5,0 ; li s0,0 ; sd zero,128(sp) ; li s9,-5 ; ld s1,16(sp) ; j inf_leave` *)
Lemma in_fail_s1o_run : forall (M : word -> option byte) (R : bvmap 5 word) (FR outp : Z),
  getr R 2 = zw FR -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= outp < 2 ^ 64 ->
  cell DPImg.psegs M (FR + 16) 8 outp ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw (addr! (AddrP.f_inflateBack + 0xf54))) M s6p_rom)
                (mkst R' (zw pcb_leave) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 0)) s6p_rom)
    /\ getr R' 21 = zw 0 /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-5) /\ getr R' 9 = zw outp
    /\ (forall q, reg_in q [8; 9; 21; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR outp H2 HFR HFRa Hop C16 WF.
  unfold pcb_leave. symex_pc_lit.
  symex DPImg.psegs ifl_C 12%nat (@nil bool) [RVal (EVar 33%nat)] [(2, EVar 32%nat)]
    [(32%nat, 2^63); (33%nat, 2^64)]
    NoRegions [FR; outp] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xf54))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_FAILS1O" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (9%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
Qed.

(** two cell facts the arms read with (J6B has them in IbA_Tab2 / IbA_Tab7, over the U segments) *)
Lemma ib_cell_read8 : forall mem a v e, cell DPImg.psegs mem a 8 v -> 0 <= v < 2 ^ 64 -> e = v ->
  exists bs, rdn DPImg.psegs mem (zw a) 8 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 8) with 64. lia.
Qed.
Lemma cell_neg8 : forall (M : word -> option byte) a x,
  cell DPImg.psegs M a 8 (- x) -> 0 < x < 2 ^ 64 -> cell DPImg.psegs M a 8 (2 ^ 64 - x).
Proof.
  intros M a x Cx Hx. unfold cell in *.
  rewrite <- (SymExec.Z_to_le_bytes_mod 8 (2 ^ 64 - x)). rewrite <- (SymExec.Z_to_le_bytes_mod 8 (- x)) in Cx.
  change (8 * Z.of_nat 8) with 64 in *.
  replace ((2 ^ 64 - x) mod 2 ^ 64) with ((- x) mod 2 ^ 64); [exact Cx|].
  pose proof (Z_mod_plus_full (- x) 1 (2 ^ 64)) as P. replace (- x + 1 * 2 ^ 64) with (2 ^ 64 - x) in P by lia.
  exact (eq_sym P).
Qed.

(** an 8-byte store as two 4-byte ones (TYPE's fixed tables store lenbits / distbits together); copied from
    J6U/InflArmLib6 (Z_to_le_bytes_add, wbytes_sd_split), which this file does not import *)
Lemma ib_le_bytes_add : forall n k z,
  Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.
Lemma ib_wbytes_sd_split : forall m a v,
  wbytes m (zw a) (Z_to_le_bytes 8 v)
  = wbytes (wbytes m (zw a) (Z_to_le_bytes 4 v)) (zw (a + 4)) (Z_to_le_bytes 4 (Z.shiftr v 32)).
Proof.
  intros m a v. change 8%nat with (4 + 4)%nat. rewrite ib_le_bytes_add, (AllocSim.wbytes_app m (zw a)).
  rewrite length_Z_to_le_bytes. change 4%nat with (Z.to_nat 4) at 3. rewrite <- (zw_add_nat a 4). reflexivity.
Qed.

(** ** The walk's memory across a serving in() (PULL with have = 0, ib_in answering bs <> []) *)
Section Pull.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac cw2 H :=
    try unfold IB_FRAME in *; apply cell_write_other; [apply cell_write_other; [exact H| ..]| ..];
    rewrite ?length_Z_to_le_bytes; lia.

  Lemma ibmem_pull : forall (b : ibst) (I0 : Z) (M : word -> option byte) (bs : list Z),
    IBMEM v b I0 M -> ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
    IBMEM v (mkB (refill (b_w b) bs) (true, bs) (b_o b)) (bc_INP v)
      (wbytes (wbytes M (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1)) (zw (bc_sp v - IB_FRAME + 128))
              (Z_to_le_bytes 8 (bc_INP v))).
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbLib6p ()) [] "#6S;p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4g0000g001;S1!s-$YS11g002<S12g002ZS13Q!s%1g003?S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003dQ11Q12Q16!sY%<O1S1=pB1!tJ%4FS1>Q10O1g004fS1?p,1vf3f2f1O4g0064S1@Q!tn$6NS1Ag007gS1Bg009<S1Cg00:LS1Dg00;YS1Ef4O3O1!su$<iS1FO3Q1@Q!sF$=GS1GQ1DQ1Ef5O3g00>WS1Hg00?7S1IQ!tW,?WS1Jf2O4!sL$@7S1K!sl$!sG%f!s;$PS1L!s5$O3O1p,!tX$A0S1Mp,1vO1Q!s/%Q!uG%g00B>S1Ng00CPS1OQ!t=,O2S1PQ1Eg00D0S1QQ1C!tr&9O3f6O2Q1HQ!tl0ECS1Rf6!v=$EcS1S!sV,O5g00G3S1T!tT%g00H@S1UQ1Uf7g00ICS1Vg00JHS1Wg00JeS1X!sQ+L1S1Y!xV+LOS1ZQ!xY'[O1S1\O1S1]O2S1^O1S1_g00M4S1`g00N1S1aQ!s%'g00NPS1b!sb%cO1S1dO1S1eQ1Y!sy%2S1fO3Q1VQ!tW$NoS1gg00OLS1h!t_+PXS1iO2S1jQ!tg&!yt$kO1S1lO2S1mO1S1nQ1`Q!tK-Q1eO1!s$%S1oQ!v&'O2S1pO3O4f0Q!yi'QgS1qg00RGS1rQ1:g00S1S1sg00T3S1t!tX+U?!{'$Z!tS$!v1&uO1S1v!uH'g00UbS1wO3O2O2S1x!u%'!sT&yO2S1zQ1F!yj$V>S1{g00VYS1|Q1W!s%$YQ!|~4!s%7Z!s+'ZQ!w]%}O1S1~O1S20!uo'!s$7S21Q1iO2!t77k!sM/2O1S23O2Q!wQ'O2S24Q!u#$W5S25Q!wj-WQS26Q1y!s|$Z!s%1!uq%27O1S28O1S29O1S2:O1S2;O2S2<O2S2=Q1{!wW%Q1q!t$+!su$!s_$>O2S2?!vW$S2@Q1|!sJ,!tG6uO1S2AO1S2B!tK%CO2S2DO2S2EO2S2FO2S2GO2Q1{Q25Q1Fg00WnS2H!u`,I!sB'WQ!s='!vQ3!uI%J!t0%KO1S2LO1S2MO2S2NQ!uN%O!uK,!sm06O1S2PO2S2Q!uK&RO2S2S!tb1Y:S2!zw,2U!tb-T!tb7Z!th'!tW$V!xf1WO2S2X!tf&Y!tf-!sq'!w'%Z!t^&[O2S2\!t^-Q!#3'&O2S2]!tY,!s='!tY-\O1S2^O1S2_O1S2`O2S2a!tH&b!xU-!s`'!v$%c!tH&dO2S2e!v$1ZES2f!tM,g!v$-f!zD+[PS2!zk-i!t@&j!u9,!sE,Q25!s4+!yY,!zZ%kO2S2l!}x$2mO2S2nO2g00\\S2oQ1|Q2NQ1gQ1jQ23O2S2pO2!zO1!y]+O2Q!sX&XQ2pO2S2q!sP1T!sP5aQ!sw4!w?,!sM,i!sM5!v?,!sM,N!t2-!tW'!tm6N!t2-!tT'!sM8!t2,!tT'!uc8!st5T!v28!st4!v/9!sM3!v/0!z^,!|9-r!z^-!#;M+]6S2s!sK,t!y7&uQ1{!vh$FQ!sE/v!y:$!s7&Q2lO2S2wO2S2xO2S2y!tp,t!wy6!u?6t!vK-!w<'!sM9!wy3!sM9!w'4!st:!v\4!sM/1|Q21!tg3!z1/!xC-!#5U12!#3d-z!sr,!tT6iQ!sG/!zf/!w@'g00^CS2{!wE,|!~B-!s=&g00_PS2}!sK,~!x1%30!so$!x4+!sH+!x1$!s4&Q!~2&31!~l'!sM01F!t6+O2!#Er$S3!sV$3O2S34!z%&|Q34!uM'~!};6!si+O2S35!sP-!xj3!sP16!sP-!}h4!sP07!sP,!|u5!sP08!sz-!|x4!sP09Q2q!#E|%Q1NQ1PQ1EQ!#E]-{O3fxO!#E]1Q1RfxO4Q!#ES'{O3O5!yv+Q!#EI$yQ1_Q!#Cn$nQ!#B[$i209bx_SbelowpB1120i217bx_d_NW!s7$1i22!s7&C!s7$2i23!s7&S!s7$3i24!s7&Z!s7$4i25!s7&f!s7$5f0!wv&1{Q30Q33Q35Q36Q37Q38Q!ulDp+01@O3f|!uo7|!uo-!sO&!ur5}!ur5!ue%!uZ%!uO%!uD%!u9%!u-+!t}%1{Q31Q32!u-UDO3p+01A!u16!s>%!u41D!u46p+01B!u7]!u-;{Q24Q2G!u7CH!u7%E!u7:E!u72H!u7:F!u75f[!tP'{Q2=Q2F!tYCL!tY%I!tY:I!tY2L!tY:J!tY60!tP'{Q2@Q2E!tYCP!tY%M!tY:M!tY2P!tY:N!tY9!tP%{Q2IQ2S!tYCT!tY%Q!tY:Q!tY2T!tY:R!tY6f!tP'{Q2OQ2R!tYCX!tY%U!tY:U!tY2X!tY:V!v49!tP%{Q2UQ2\!tYC\!tY%Y!tY:Y!tY2\!tY:Z!tY6m!tP'{Q2YQ2[!tYC`!tY%]!tY:]!tY2`!tY:^!v49!tP%{Q2]Q2e!tYCd!tY%a!tY:a!tY2d!tY:b!tY6t!tP'{Q2bQ2d!tYCh!tY%e!tY:e!tY2h!tY:f!v49!tP%{Q2gQ2n!tYCl!tY%i!tY:i!tY2l!tY:j!tY6!tP+{Q2jQ2m!tYB20!tY%m!tY:m!tY120!tY:n!v49!tP%{Q2rQ2y!tYC4!tY$21!tY921!tY24!tY922!tY6x!tP'{Q2uQ2x!tYC8!tY%5!tY:5!tY28!tY:6!v49!tP-p+02;p+02:p+029!tfC<!tf%9!tf:9!tf2<!tf::!#=s5+027g00`\S3!tZ$NO1g00aoS3;g00c2S3<p+02O!#W'/2PO2S3=Q1eg00d:S3>g00eSS3?!u,0Q!#el$O5Q3;Q!sn%P!#Ws0]O2S3@!sn%fhS3AQ!si2R!si5Q!#X^?5O1S3BO1S3CO1S3DO1S3EO1S3FO2S3G!t9%hAS3H!t93S!t95R!t9:ZQ!t1%IO1O1S3JO1S3KO2S3L!t-%i[S3M!t-3T!t-5S!uA<2AO1S3N!t-%OO1S3!w9$QQ1o!#IR+5g00k5S3R!su&T!sA+!#b~&Q1aQ1bO1!#XI'g00l9S3S!#d8$mLS3T!tv3V!tv&2O7Q!t%+UQ1W!sC$g00ngS3UQ1B!s\0WO3O1S3V!#K9$!tL21AQ3VO1Q10Q!tI&10@S3Wg011ZS3X!sp0XO3S3YO1O1Q1WQ!t8%!s6%S3Zf0O2O3i261jpB0126O7!vm,VQ1mQ1o!ty&WQ3ZO2O5Q!#P5'1A!u+3Y!u+%[O1S3\!#Qu%@!tu$\Q1FO3!s7$!se$!#MV&!t'&XQ3UQ3[O1O2S3]O!#Oz$WQ3]Q3\O2S3^Q2~!#RN-!xR'!sR'3^Q2tO2!s$'Q1{!u=,!#YE+Q!#i@-5!sK3W!#_713_!z<$12oS3`!w+%4BS3a!#37/G!us,ZO3S3bO3!vC'!t&/^Q1e!s^$!sl$_S3c!sl/3bO3!xS,Fn010!s#$20000!twA>O2S3dQ1og015<S3e!#4h/!ta$f!ucB1YQ2^O1S3gO2S3h!sr%6KS3iQ!sbG18O1S3jO2S3k!vO%7ZS3l!sb'!s_>!#3n'uO1S3mO1S3nO1S3oO1S3pO2S3q!t[%8kS3r!sw&!xS,O2!ys$IQ!vk1!wY/[O3O3Q1JO3Q!#j>'!x:$Q!x5=\O3O3S3sO2!#]d+3!}p,Z!#8W,!~s3!#^&&!}K':6S3tQ3s!~\%!#Xd&!vm0ZQ!#j@-2`O2S3u!ul%;MS3vg01<_S3wQ!~42\!#3\%!w%0!ss11YQ2KO1S3xO2S3yQ1o!#Xi+5!v[&0Q3>!#4_2]!#xK&1>7S3z!vZ%!t2+\!#6b<8!#]c%3{O1S3|O2S3}!uA%?LS3~p,1vg01@]S40!tB3^O3O1S4!#5~$5!t??lO2S42Q1oQ!sx+B9S43Q!scG!#:{16O1S44!vf&1S45O2S46!{'%CVS47!s{%!syIZQ!sq/8O2S49!sq%E2S4:!sq+0Q1@g01FOS4;Q!v$5_!wD+GjS4<f0!z=1^Q!#n|AZQ1ZQ!|[$4=!t]'!tc'>O2S4?!s\$5O1S4@Q!#yC%!sg/!#<~$N!sb3A!{<+IES4B!u,3`!#;++!{L%i271opB1127!}e'!$$?&1J_S4Cp!#C>%\O2g01KmS4D!z<$Q1jQ1iO3Q!s6%^!|+-M!s<+_!#As,W!s<+`!#=G+!#nh'!sB'a!#63,`O3g01M2S4Ep,1v!uB3dO3O1p+02bO3f9g01N?S4F!sF$!#D\0J!sK%4!sA$!#494f0O3S4GQ1JO3i281ipB0128g01N]S4!sq%JO2!#4+/eO3S4I!xw%6O1!#4e@4IO3S4J!#4X9c!#4XJQ3tQ4J!#4S&!#6$LfO3O3S4K!tN:d!tNPK!#AY%!#I1Ag!#I1$d!#I19d!#I11g!#I19e!#Jq7!umIhO3O3!uj:g!ujO!t1=i!t1$!v/$g01O7S4L!sC$!sI-jO3!z5'!u%8!z;%MO2S4N!ty-!zA%f1!{18gO4S4O!vf%6!z6?O!uw3!tn5k!tn%!v8+j!x|PM!#3Q&!t|>hO4S4P!x<$O6!t7,i!wI]4P!w<'!#8@/j!#DoFjQ3_Q1e!yTDlO3S4Q!#DT5j!#DT-!#@b14Q!#DOLjQ3dQ1oQ!#D91!tF$R!u,7h!sT$iQ!sD9k!uK$l!sD'!sA/q!s_$r!sA&!#Bu-!}zAm!}z%j!}z:j!}z2m!}z:k!}z6A!to,l!w|Gm!w|JoO3S4S!w|6m!w|?S!w|Mm!w|9!tF$T!u,7!w|+!sD8!w|+T!w|1m!w|-T!w|3!si-n!v6I30O3S4U!v66n!v6?U!v6Mn!v68!tF%V!up4n!v6-!sD8!v6+V!v61n!v6-V!v6/!{2B31!{2%n!{2:n!{2131!{2:o!#:-7!tm'30!wUJ2!#:9$!un131!wR>!sd/3!#MD$!w_H31!w_93O3S4W!wA331!w_-!sD8!w_+W!w_031!w_-W!w_1!sg-2!uXJ4!uXO2!uX94O3S4X!u:42!uX-!sD8!uX+X!uX12!uX-X!uX,!z7C5!z7$32!z7932!z725!z7933!z7A4!vwJ6!vwO5!vw97O3S4Y!vY45!vw-!sD8!vw+Y!vw15!vw-Y!vw/!se-6!tY98O3S4Z!t;46!tY-!sD8!tY+Z!tY16!tY-Z!tY'!xPC9!xP%6!xP:6!xP29!xP:7!xPA8!ux9:O3!uW49!uu,!sQ/;O3S4[!sT7!v,+[!v,19!v,-[!v,,!sc-:!t99<O3S4\!t94:!t9-\!t91:!t9-!sA$!w>E=!w>%:!w>::!w>2=!w>:;!w>A<!uX9>!w>6=!uU,!sQ/?O3S4]!ue1=!ue-]!ue'!sq->!sq9@O3S4^!sq1>!sq-!sA%!vVBA!vV%>!vV:>!vV2A!vV:?!vVA@!u89B!vV&!sN+A!u5,!sN/C!v~,10!#Wv$OSQ1O!s4%O2S4_!u4$0Q10f1f0O4g01OjO3S4`!t',EQ1WQ1jf1O2S4aQ1oQ1rQ1:Q1sQ!$Qf+1Q9S4bQ1vf!#:Q%S4cO5!#XS$!#Xg$i291r!s1$9!wl0B!t,%Q3|O2S4!}U$!$9a'5!sP8!#Zc$3oO1S4eO1S4fO2S4g!s`4g01Q_S4h!sk>2_O1S4iO1S4jO2S4k!#`Q$R;S4l!tL>9O1S4mO2S4n!sW%SPS4o!sW:2MO2S4p!sO%TfS4qQ4o!uS<3xO2S4rQ1oQ4?!sJ;pO2S4s!ug$!#^_C\O1S4tO1S4u!#]{,2S4v!t+;FO2S4w!t+94e!#^`$!tt$y!sh;gO2S4z!u:$9!v4;`O2S4{!sJ$6!sn;!wZ$|!vX%UCS4}!sO%!xA:3PO2S4~!u/$!$Uq4!s%12:!#a&0!#a2'50!|g/!yD1!s%&}O1S5!sT&2O1S53O2S54!tF'!wF2!$Y0'!#c6'D!tI9O1S55!#lb0!s$3!#4DBE!#4D$B!#4D9B!#4D1E!#4D9C!#4D5U!#3,$Q!~x/GQ!~n%!~I3!~D6EQ!~9@EQ!}v6!xV3EQ!}V$Q!}Q4EQ!}>$Q!}94EQ!}-$Q!}%9EQ!|v:EQ!|k%!|14EQ!{~%!{`4EQ!{U:EQ!{J:EQ!{?$Q!{::EQ!{/%!zM1EQ!y}%!y>E!sq-F!wAAF!wAGF!wA;F!wA;F!wA@F!wA;F!wA;F!wA;F!wA;F!wA;F!wAAF!wA8F!wAH!}WCI!}W%F!}W:F!}W2I!}W:G!#>u@H!x`AI!x`GI!x`;I!x`;I!x`@I!x`;I!x`;I!x`;I!x`;I!x`;I!x`AI!x`8I!x`J!so-J!vxGJ!vx;J!vx;J!vx@J!vx;J!vx;J!vx;J!vx;J!vx;J!vxAJ!vx8J!vxF!|XCM!|X%J!|X:J!|X2M!|X:K!|XAL!x?GM!x?;M!x?;M!x?@M!x?;M!x?;M!x?;M!x?;M!x?;M!x?AM!x?8M!x?H!ss4N!vW;N!vW;N!vW@N!vW;N!vW;N!vW;N!vW;N!vW;N!vWAN!vW8N!vWD!{nCQ!{n%N!{n:N!{n2Q!{n:O!{n8!u:2Q!wv;Q!wv;Q!wv@Q!wv;Q!wv;Q!wv;Q!wv;Q!wv;Q!wvAQ!wv8Q!wvF!sk-R!vO;R!vO;R!vO@R!vO;R!vO;R!vO;R!vO;R!vO;R!vOAR!vO8R!vOB!{ECU!{E%R!{E:R!{E2U!{E:S!#85@T!wn;U!wn;U!wn@U!wn;U!wn;U!wn;U!wn;U!wn;U!wnAU!wn8U!wnD!si-V!v4;V!v4@V!v4;V!v4;V!v4;V!v4;V!v4;V!v4AV!v48V!v4@!zzCY!zz%V!zz:V!zz2Y!zz:W!zzAX!wS;Y!wS@Y!wS;Y!wS;Y!wS;Y!wS;Y!wS;Y!wSAY!wS8Y!wSB!sg-Z!uq@Z!uq;Z!uq;Z!uq;Z!uq;Z!uq;Z!uqAZ!uq8Z!uq>!zDC]!zD%Z!zD:Z!zD2]!zD:[!zDA\!w8@]!w8;]!w8;]!w8;]!w8;]!w8;]!w8A]!w88]!w8@!se-^!uQ;^!uQ;^!uQ;^!uQ;^!uQ;^!uQA^!uQ8^!uQ<!yaCa!ya%^!ya:^!ya2a!ya:_!yaA`!vp;a!vp;a!vp;a!vp;a!vp;a!vpAa!vp8a!vp>!sc-b!u6;b!u6;b!u6;b!u6;b!u6Ab!u68b!u6:!x~Ce!x~%b!x~:b!x~2e!x~:c!x~Ad!vU;e!vU;e!vU;e!vU;e!vUAe!vU8e!vU<!sa-f!ts;f!ts;f!ts;f!tsAf!ts8f!ts8!xHCi!xH%f!xH:f!xH2i!xH:g!xHAh!v:;i!v:;i!v:;i!v:Ai!v:8i!v::!s_-j!tX;j!tX;j!tXAj!tX8j!tX6!wjC!$DH$3!$DH93!$DH13!$DH93k!wjAl!uw;m!uw;m!uwAm!uw8m!uw8!s]-n!t=;n!t=An!t=8n!t=4!w4B4!$@J$3!$@J93!$@J14!$@J93!$@J@40!u\:41!u\@41!u\741!u\6!s[-2!szA2!sz82!sz2!vVC!$<i$42!vV94!$<i14!$<i94!$<i@44!uAA5!uA85!uA4!s_46!s_86!s_0!uxC!$:9$4!$:994!$:914!$:9947!#`0E49!t~89!t~2!sW-:!sW8:!sW-!uUC!$8P$4!$8P94!$8P14!$8P94!$8P@4<!tv8=!tv/4FQ10Q1!s+%!%d&'g01V[Q10Q3W!$m,14AO3S56O1S57O1!$x;%56O1O1f0O4Q!%d\'i2:1zpB012:Q4H!uV,!sF&2!$x&44@O3S58O1O1!uR$!$[g%!t`+X0S59Q58!sl-3S5:eQ5:g01YD!w7456p+04!$8|94!$8|1!uO%;O5S5<!w06!$9&'S5=!%cU$Q1g!%]]03Q3{!$,g$>O2S5?!$m`$5@O1S5A!wd$S5BQ1;Q1{Q1|g01ZRS5C!$7~$f0O2S5D!%Kn$5Dg01[bS5E!|o$4FQ1=!tU&A!tU%f1O4S5!s>%@Q1=f0g01]2S5GQ1<!$_k'7S5H!sd%!sa$f1O1Q5Hp+01cf1f!%Mg$|Q!tQ+1O2S5I!tQ&IQ!tL%eO2Q5Fg01]TS5J!tQ&^!tQ$!yI$Lg01^`S5KO1Q1>Q5K!wq$_LS5LQ10!sz%Mg01_jS5N!x8'`HS5Og01`lS5P!s;'aWS5Qg01b6S5RQ5Rg01bVS5Sg01c6S5TQ!sQ&Q5QQ!sG$Q!sB%ZS5U!$<U$dES5V!{5%O2S5Wg01dhS5Xg01eOS5Y!sA$4O2S5ZO4g01f2S5[O7S5\Q5GQ5RO1Q!t59Q!t0$Q!sx$fRS5]g01g9S5^!s<$ZQ!tD&]O2S5_O3S5`O4Q5[O7O8g01g\!sz,SO2S5ag01h>f0f2Q!$kj%RO!$y`%g01i0f0f2O2Q1RO3dg01i\!uJ%f1O3O4S5bi2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!y&$>S5cQ10!%Rm$!z4%d!%&K&Wf!%1W%5e!$pY&pB1!sZ$ff0!#wu'p+02OO2i2?7__arith!t6$?S5gQ4Fg01j;S5hQ1eQ5h!%&D%1^g01jZS5if!%or$5j!%_y%4mO2S5kO2i2@1n!tq$@S5l!yr%Q!ym/Q5MQ!yY&Q5O!wm9!x+@!wt12`O2S5mO3S5nQ!y:$k:S5o!sJ$!x=%yO2S5pQ12!$:V$3S5q!xE&S5r!yHJ!tB%`!sy&4@O2S5sO3S5tQ5]Q!t=&pQ1:O3S5u!t,+vO8Q5aQ5b!xQ%!xE%!x<%!x4'w!x4'Wf!uC'x!%Xy$5y!w<&5e!t@&zQ5kO2S5{!xC1|!xC2KO2!x8%g01k]S5}Q1<Q1fO2S5~g01l=S60Q!%r;/61O6S62Q4FQ!x`,K!#3_%1^!#3_%2O2S63!#3_$63Q5jO2O2O!zN%@p-0p-0Q!$GQ&mNS64Q5Kg01mnS65g01nZS66!sD%oCS67!sR$cO2S68Q!s?$Q!s:&!$kJ$O2S69!s9'bO2S6:O3O3g01olS6;O2!yo'O3S6<!#4c+20XS6=!wW$LQ1!}9$S6>f1g0216S6?!#9h$4S6@!zEBg021TS6A!sB:28S6B!sB7f4O6S6C!yhB!#4t$3!wH+DQ5X!zp'!$}B91Z!s>-3Q!$Ei$S6E!$AF96FO2!#4n&7S6G!{Q,!}+W!|{%!ty$H!{Z$Z!t&&!s}'g022\S6I!sk8!vd9!tAB`Q5]Q6D!t6'!w4:5O6S6JO7O6O8!|}Ci2A4__x2!s4$Ai2B4__p!{#%Bi2C4__p!sB%C!{5/Q1{f2Q25f1Q!vr$2S6KQ1|Q21f1!#E$$!}^$f2!#6t$6Lf3O2f5O2g023@S6M!}e+!s+/12>!s+$A!s+$B!s+$Cf0!|k&1WQ1^!~U$O!%a?$zQ63O2S6N!sD$!~L&f1p+03CO6!~N%Q5~Q61O6O7O6!#A%+A!#A%'6OQ5AQ1pf1O4Q5JQ6OQ5@!s6$Q!#7N{!s+$6H!yW&5>O2S6PO3!yg'!uJ$QO3!yi0S6R!#=`J!s^$^Q10g023]S6S!s=$ZQ6PO3S6T!|`'lO2S6UO3S6V!#=i'!#7@A6W!s`$!%~,&21!u3$!u$&Xf0O2S6Y!#<a'Q1gf!sH%S6Z!t>&[!#<l16\f0!#EA'p+02k!#7O&S6]!#6z&o!#<\+5@Q!#<W'6^Q5!sU$012@S6_!wwwZQ5XQ!#;c+6`!#;cN6V!xA'PO2S6aO3S6b!wd$u!w8L!#@`%f0!#;G$6!#@`$WQ6[!s|&e!u{&!vs/f!vs2g!vs'Q!#;?%pO2S6gQ60Q!$x+-2S6hO6S6i!w?1!#;;&5@Q!#;1,6^!#;1:Q!#9q+Q!#9HCQ!#7'D!{`-!#6Im6V!#6I1!#6-I!#5~$!#5v$!#5n5!#5]$6Xf!vm$j!#5`'Q1gf2!{s&k!{s&l!#5k&Q!#5fZ5@!xt&mO2Q!#5^%h!#5^,2k!#5^'6gQ6h!#5^$i2D2Hx!u3$Di2E1!s1%EQ3:Q5BO1S6neQ!s&-g024@S6oQ3<Q5=Q3=Q1e!%@H%56O1S6pO1S6q!#66$Q!sN$!#Pe$!sP%6q!#Ml$p+01`g025OS6r!%9N,!u6$s!#3<%!%so01F!sE&t!s4'Q!{Q-000S6ug026@S6vQ1yQ2;O2S6w!%|A&yO2S6x!sa';!%v$+<!sl3y!#4c&!sY$zQ4hg026hS6{!s}%f!#Q-$000i2F2Ha!vO$FS6|Q!sS$!t1'!s~/!sF$}Q6r!%;s,!xl$~!sT'T!ua3>O2S70!s4'Z!ts271Q!u\&CO2S72Q!uQ,C!uQ,D!s\33!tq&!uA&C!uA,!u;&74!u;1D!u;275Q6r!%xr,!tt$6!vO'!&,j+!u0,?!tR37!sh$X!x`/78!sh'!$G0&2Q!xU,c!sh39!ur'kO2S7:!ur-k!ur,l!s\3;!ur1k!ur5<!ur1l!ur3=!u0$x!y/%7>!u&'xO2Q6z!s4'z!tF3?!#:%Y\!#=ySQ5ZQ6aO3S7@!#9IJ7A!s^$!#Ry/!wY%B!#9>17Cf0!ze+p+02`O2S7D!#3W$i2G7__sat81!s7$Gi2H!s7&!#9c$Hi2I!s7&3!s7$Ii2J!s7&4!s7$Ji2K!s7&5!s7$Ki2L!s7&!#4e$Li2M!s7&7!s7$Mi2N!s7&8!s7$Ni2O!s7&9!s7$Oi2P!s7%90!s7$Pi2Q!s7&!tx%QS7EQ6sQ6uQ6wQ6yQ6|Q6}Q6~Q71Q72Q73Q74Q75Q76Q77Q78Q!z=+4mO2S7F!z=,4m!z=+!#<u/!xu$G!z=04m!z=5H!z=0!#=_1FS7IQ7:Q7;Q7<Q7=Q7>Q!yq\!#V=NWO2S7JO3S7K!#A507L!#A5N7@Q5sO3S7M!#A&/S7N!zbCQ!#UV-!t\$O!#A5$7P!vI$WQ7B!#UV$7Q!#UV$7R!zx/!zu2^O2S7S!zu%!zj%!z_%!zT%!zI%!z>%!z3%!z$%!yu%!yj%!y_%!yT%i2R!ye&!{N%Ri2S!s7&!{N%SS7T!yvT!xV55cQ!#]23XO2S7U!u@kS7V!#X,,l!u&UFQ7GQ7HQ!zf85wQ!#Y}3V!#E_&!u3e!s+$R!s+$S!#OK&S7W!#ZN/!&2`$1WQ3=Q5iQ1eO1S7!vb$YQ1^!#<g$5jQ3=O2O!#Jf%!x#f!#S#%!}Z2!#YRF7LS7Z!}vU7K!#FI0!#KaFDQ5mO3S7[!#Pt07\O7S7]!~E+!t]XM!#:=+6DQ5_O3S7^!tkN7^!#3?%_Q5]Q!#:x+7!#HjH!wG&!xk%7Of!#B@&Wf!%`r%7`f0O2S7aO2S7b!sO'QQ6L!sP'Q6L!#3f%cQ7BO2!#;_0!#Hb$!{A-!#3t-3VO3S7d!te$?i2T8!~y$12!#9r$Ti2U!s8'!{q%Ui2V!s8'!#3F$Vi2W!s8'!#;o$Wi2X!s8'!#;p$Xi2Y!s8'!#;q$Yi2Z!s8'!#;r$Zi2[!s8'!#;s$[i2\!s8'!#;t$\i2]!s8&3!#;u$]i2^!s8'!u&%^!#Y:'=Q7EQ!#53g6WQ!#UQ234O2S7e!vW%!s+$!#53af!#Q}+6_!#53q6cQ!#Sl232O2S7g!u6k!s+$!#56%S7h!#N~&S7!#TL0!z{&YQ5@!z{%6^!#4~q!#a&,!#5%R!#4eGSQ10!s+'D!#];$7jQ6QO3S7k!#4F'l!#4Ak7jQ6UO3S7m!t'+nQ6C!#3dJ!#UP%!v3,|Q7OQ1gQ6Z!#^G$7oO2S7p!#3],lO2S7qf3!#3L6!#U0$f!sn$6m!x%$!&S%4p+037O!~j%!yqf!#Ub'=!$%p$Q5B!#TZ'O5S7reQ!s&'!sF2!%nn0Q5<O3S7sO1S7tO1S7uO5eQ!#V#+@!sY$AQ6pO1S7v!#Uw5!sH$7v!#Uw+_!#AojQ!#Kn&!vMeS7w!#3Dq!#I9W!#HK-v!#GhF7PQ!#um0Q!#G'l!s+$!#4L'xQ7VQ!#BZ;@Q!#BR$y!#BR/@!#BR~!#BRJQ!#@ya!#{2$!#@kI!#@]$!$%w+!#@]P!#@7'5z!#@7'7cQ5e!#@+8Q!#?i&!s+$T!s+$!#JW$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#>=/wQ7xQ7fQ!#9|8y!#9|/@!#9|~!#9|N!#93a!xS&!#8}+z!#8}]!#8g'5z!#8g%{!#8gH@!#8g~!#8g>!#7J%O5S7|eQ!s&'!sF23AQ7tO1!#8N0G!s@$H!#8N%}!#8N5!sH$7}!#8N+^!~jj!#_b~!#_b-!#Y$$3FO2S7~O3S80!#_mIQ!#_j3!sk$81!xz1!#:en82!#:e~!#:eV!#OqD80!#Oq$83!#v6O!|x$!#[r&81!#O2$84!#v%3!#;Xz85!#;X?G!#;X$86!#;X/G!#;X~!#;X~!#;X-!wo%!#;XO!|B,!#;XY84!#;X-81!#;X~!#;X282Q85!#;X;86!#;X/G!#;X~!#;X~!#;X1!xS&!#;X&!#;Uf84Q6lO2!#;RHG!#;R~!#;R>!#:N%O5S87eQ!s&'!sF23H!#;R5L!s@$M!#;R$88!#;R5!sH$88!#;R+]!#;R~!#;R|KO2O3S89!#;O\KO2S8:!#;O};!#;O~!#;Oy9!#;O%<!#;O]:!#;O%=!#;O~!#;O0>!#;O?L!#;O%?!#;O/L!#;O~!#;O~!#;O/<!#;OT9!#;Ob=!#;O/:!#;O~!#;O3;Q8>!#;O<?!#;O/L!#;O~!#;O~!#;O2<!#;Ot=!#;OML!#;O~!#;O>!#:K%O5S8@eQ!s&'!sF23M!#;O5!&`D/!#;M5!sF1!#;S'\!#;S~!#;S|PO2S8AO3S8B!#;V\!sk$C!#;V}D!#;V~!#;VyB!$4f$8E!#;V]C!$4g$8F!#;V~!#;V0G!#;V?QQ5iQ1oO1S8HO2S8I!#;^/Q!#;^~!#;^~!#;^/E!#;^TB!#;^bF!#;^/C!#;^~!#;^3DQ8G!#;^<I!#;^/Q!#;^~!#;^~!#;^2E!#;^tF!#;^MQ!#;^~!#;^>!&tB1S8JeQ!s&-g0280S8K!#;S%!&tPC!&RJ&TQ6pO1O2S8L!#;y%!sj$!#;y$!slE8L!#<7+[!#3Af!yf3!$g$$!yk,!#7f?!$eg'!$e}$8M!~B$M!~o+!y;9Q1|!uW,!sc'f0!x<kS8N!#?H~!#?Hm!$6j'8O!|aCS8PQ!#?5,f!w5$Q!|M/S8Rf0!yX+p+02PO!$<QkS8S!#??u!#4}V!#?7E5ZQ6DO3S8T!$F2/!#?zN5Zg029@S8!#5Z$M!sw$O3S8V!#@2O!#:b/!$FE%!x%%WQ2<O!$:''g029cS8X!{u'f2O2S8YO2S8Z!#@_3!#5~$f0!'ZV,!xc-NO3!xck!s+$!#@}'[!#@}>!#4g'!u:,!'\S,O2S8\!#A6-!'RY-!#A<r!yk6=Q10Q6>f1!$uK%3O2S8]O4S8^!#<+CZ!zD\!$tr$Z!#5s'_!$BF$8`!~Z2a!#<oATQ5]Q8_!#Ao'!#=e`V!#LJ+8_!$Bp$8b!#CHG!s[&b!#]T%c!u=0!{rKi2_4__x!%11$_!wz,!y`'f2Q2`O2f0!yB%8W!&C;$!#>x&ZQ1Wf3!$sP$8d!|O'Q8dQ4@O2f!#mF9!s+$_!$C+/!|I63T!#?8/!#Ddh@Q8NQ8SQ8[!#Dg<\!#Dg-!|%~!|%6!{gy!zq%!$=e-8_!$=e$8e!$=e$8f!z1H8_!|:2g!{eoe!$><$8h!{eOh!#Qc%i!{eX!{]98WQ1gQ6kQ23!{S$1|f!{h$!{^1Q1gf3!$mN$8j!$mN$8k!{i,kQ2P!{iGh!{i?Z!{in!#G{&@!&rr$Q5B!#F^GO7S8leQ8le!s^O!#H+'7t!|J$7eQ4FQ!%B-1!s6+!t#%!$~B'@!%DO'!%?i&8m!w7$!%@o'FO2S8n!tM4!'9F%2:@S8oQ10f0p+04?O3S8pO2S8q!tc$!&u;&!sI%1!t@$O3O1!t1$!%9U$8r!%?t%6O7i2`1l!s3$`Q!%EO%!tV+0!u1&8mf0!t\9!tO%2S8s!tJ/!tB%1Q!t6,S8t!&w~%:!t4&!&w<'!t4-!tI-!t;1f0Q!sg-1!%A]&!uE'u!$zG%!'m]'!%C$%0!%&'$!#M|$!wF+B!wF5v!wF0!#AA$w!u`,!uM-A!&|R$O5!tZ&!#b~$6O!sg1!#B9+!#?v%x!ss8@!sG$3S8y!#cV2AQ!sY-8y!#ND+Hf1!#Za~!#ZaA!${698O!#4{AZQ5X!$[n+O7S8z!#6W'8z!#FVO1{Q!x^&!vz%!s7$QQ25f!#FF%{!#F>:!y4&f=f<!#F4lO2!%#eZ!%6DVWQ!$_V-S8|Q6C!#K1-!#P6f8!%0d+!#YpX!wW$f2!$n^&!#KH$}Q!#hg'2!|-/!+1%$8~!w{-!#ZA:25f!',T,2f2!}#+!%#Y$?O!$]9$?S9!%8>-!w^1!#Hk+!s1%8]f3!#W,&O4O4!w}Z6J!vyA!%>Q%!#Hs$uO2S91!x3'92!x0F!#Q=G91O3S93!#Q=[8VQ8MO3S94!#Q,1!#?TN!x|40Q1{f3Q8{!y#&Wf!xd$!#QH,Q8~!#Zu,95!$u$3!#?A4!y'+!#8T$2!'3^,!y-4;!%,a&S96Q5gQ!%GB1!#Pd'8wQ5i!%F0'!tY$7!#PU-8w!#GL-!#6|,!#6^-1!z6/4Q5KQ65!%G80dO2!s7'8Q69O3O3Q6;O2S98!sX:e!sX0:!sX-9!#7j&O3O3S9:!{N=!#QA$4O2!{U1S9;!#8BZ|Q92O7S9<!z{C!#G`V93!#Q=/Q8a!#HYa!{:%!#Q2I!#P|$!#5_+!{iRi2a4__x4!s4$a!y%0!#:K,!#5P$9=!#QC+1f4O2S9>!|,$!s9%3!$mO$9?!#;3%!sR%9!|U$4!#QO$9@!|V+9@!$0v$9AQ8~!#Hh/!|S=a!#;a,!%Eb+6!|R,5p+03J!|R'i2b6__sat!#I0$bi2c!s6%!#6z$ci2d!s6%!sV%di2e!s6%!$m1$e!#oG,90Q96Q6]Q6!#Q^697!#Q^-!}2T!{r-!{IE!{&~Q!#Q2+!#P]c!{&&!#POH!#PA$!{&\!zz6!zi+9>Q1gQ8j!#PO,3!z^5Q1gf4!%H6$1lO2S9B!zf,BQ2PO2!zc[h!zc:M!zc'!zY%!zO%!zE%!z;&!#q0+!#L{$1O2S9Cg02:]f1O1O6!#JJ+!%Mv&O3S9DQ!#I7<Q9CO3O5ei2f2H!'d=$f!s+$6!#P_+!#LE:!#Ls0!s~-?!#MS09EO7e!#N/+>O2S9Fp+01GO6Q8ng02;>!%G4+1S9GO!tL-!#PX59FQ!sz&!sK>!'9,$8o!xm$!#R1$!tL%3S9HO2S9IQ!#P~3!sO/?O3!u=0O7eQ59!%BY$9Jf0!tr/!#MT-!%n~$7sO1S9K!#<v$L!tk41AQ9KO1S9M!tS-!%p#/!%rF;BO3S9N!#Qp%!%nE7?!%nE1BO3O5S9OO3S9PO!'j2/!s6%!'j/$!u],!#SO5;!#RA%5@Q1of0!#PO&g02;_S9Q!#x#%!sD$!s_,7fQ7hO7Q8nQ!xB%!#x~&!'k%$8nO5S9ReQ9Re!sB39LO5!#W<?!'kW'8qO!'k:,8q!'k::8nO2S9S!#Ad&n!s_$S9T!'k'9!sU%U!~n$T!'k-/!up$`!#U^5!#OB%!tY&f0!tX/!tG-f0O2S9V!tF-!t5&V!t55:g02<mS9WQ2v!u[,!tC,FO3S9X!t25!#K/,S9Y!t9&S9Z!t<-Y!t<+S9[O2!$&Vl!#xWS!#TE<!%_N93O6!#:&,!#x^D!s+$!#IK'{Q8uf1O2Q!#xa0!#Ng+w!v\+p+02C!#Stlg02=HQ9XQ9[!$-e~!#GY%Mf2Q6>!#Oz,!#=K96C!%TwXD!#gD+6DQ5WO3S9\!#gDM9\Q8_!%_U%!sl'8_O3!#>1+7!#TnV2of!~'&f0!%@Y$1FO2S9!'v_+9]!xm%W!|w'!#T\59Z!|t-!#:9&!#Yml3O4Q!#;J+!#4z'9F!#4z-9F!#3H9!sN$S9^!#3I4!'x`0e!t$-I!t$0I!t$<IO2S9_!t$5_!t$2!#;I%!t/,M!t/0M!#7,:9!%8;+9L!s\$S9`!#7&9!sR'9`!tK2!'_`34AO!'_`$!&,h&@!'PK%4N!#:I%8f~!#;s2J!#>N$4S9ap!&+L%!sf+?!'Q3=9a!'P~%!tU5B!tU2A!'Ji/4G!#>G+!'JL3!tt&{!tt8?O4S9bp+04<!tt/@!'Kp=9!'|NA9W!#<b%9D!#x9+!%bu-5S9cQ!&3j&Q9D!v0/!tK$O2S9dO5S9e!sM0!ta&!#X`%5S9f!sl1!'HH54CO3S9gO1S9hO5S9i!sX1!'Db&!sH%jO5S9k!sH1!'AT&!sH%lO5S9m!sE-!'AK&!sE%nO5S9oO2S9pO2S9qO2S9rO2S9sO2S9t!#j3,!v56!#ia4!sL8!#ih'E!#ife8PQ8R!%II1ZO2S9u!#4?jS9v!$L:~!$L:J!&%;J7@Q!$L+R!&$Q$7B!$Ky5!%O?k!s+$!$1z&9w!xhf!%6R$!xVoxQ!%Q1~Q5|!vn|y!%P}'9z!#d18!}@+8HO2S9{!#d,-!%cv+!$+Yq!{K=!#XsV!{@&`!#A~Ht!$&61!{mE!vJ'f!%ut%9!s3&!#_r$}!#=2+}!#_r%~!$&:$!|:%!#42,O1S:!$Dtk!#_=-vQ!|Hh!%LX66O2S:1!u'kS:!#kP'!%LXzQ!%NVl!s+$!%ZV&!%LC&:3!#cA6{!#cA-!|F|!$SeW!$>_VnQ5]Q!%LA'!#LCG!$5Z':4O7S:5!#c~_!~1%!$U'+!#M1E7m!$5O$:6Q!$5OV!v~&!x=%5xQ7o!#cm$1f0O2S:7O2S:!+kn&7BQ6l!~U+6l!~u%:9!$52:!$5+-!#?v,3]O3S::!tZ$!$4~n=Q9ceQ9WQ9eQ9s!#By+!#Eb$9d!#Bm4!s@+!&J2&!zme7AQ7C!#<tn:;!#BL~!#BLU!%m2H5yQ!%l_0!#>&z:<Q9xQ!#=}:3_!${E$:=!$fe/_!#=q~!#=qfM!#=qS!%eZ,!#=qLQ9|Q4@O2Q!#=e&9~Q9|!#=[+Q!#=Nw:;Q:<Q:2Q!#9J7:=!$f-/_!#9D~!#9DK!#7~D7n!wlA!#7F$!%jHZ!#7&$7q!v?$9!%ig;Q!#6Uxe!#6U$fQ9r!#RP,!#Tj-!#6Z%9Q!#Ws2!sE&9xQ9yO7!s-%!xi<!&D,$7XO2!#?=/^!xq~!xqpz!xqG!%V\Z!xq&{!xq&!%VT;!xqyWQ9iQ9q!#<D,dQ1oQ9h!#<D5!s@'!#<D$x!#6`~!#:R?!%#=^2>O2O3S:>!#V6N!&1#0>O2S:?!#V@1!#>Xn@!#Y~~!#Y~r!v~%:>!#F+%A!#Z4Y1WQ:?!#EO%!#Z?~!#Z?0:C!#?K?d!#VD$:D!#?K/d!#?K~!#?Ke!wJ&!#?KN!{u,!#?KN!#VA$!{u$E!$/5$!#?U,:E!#?U~6O=Q:@Q:C!#?U<D!#?U/d!#9b~!#9bm!xHF!#PUI!#:4$!xH-!#:4U1|Q:!#P'+:9Q:?!#:<~!#:<3i!#@/$kQ9p!#:@,!xW$9j!#:@5!s@'!#:@$t!#:@~!#:@{3gO2S:FO3S:G!#:C[!sk%H!#:C}I!#:C~!#:CyG!#:C%J!#:C]H!#:C%K!#:C~!#:C0L!#:C?h!#:C%M!#:C/h!#:C~!#:CfJ!#:CTG!#:C[!{u%N!#:C4N!#:C~6O=Q:IQ:L!#:C<M!#:C/h!#:C~!#:C~!#:C/J!#:CTG!#:CbK!#:C/H!#:C~!#:C3k!#:C$mQ9o!#:C,kQ1eQ9l!#:C5!s@'!#:C$p!#:C~!#:C|jO2S:OO3S:P!#:C\!sk$Q!#:C}R!#:C~!#:CyP!%'v$:S!#:C]Q!#w`$:T!#:C~!#:C0U!#:C?k!#f,%V!#:C/k!#:C~!#:CfS!#:CTP!#:C\!{u$W!#f73:W!#:C~6O=Q:RQ:U!#:C<V!#:C/k!#:C~!#:C~!#:C/S!#:CTP!#:CbT!#:C/Q!#:C~!#:C3me!#::,qQ1oQ9n!#::5!s@'!#::$o!#::~!#::|pO2S:XO3S:Y!#::\!sk$Z!#::}[!#::~!#::yY!#MW%\!#::]Z!#MW%]!#::~!#::0^!#::?q!#MW%_!#::/q!#::~!#::f\!#::TY!#::\!{u$`!#MW4`!#::~6O=Q:[Q:^!#::<_!#::/q!#::~!#::~!#::/\!#::TY!#::b]!#::/Z!#::~!#::3oeO4!s$,Q1{Q9cQ9tO2ei2g4Csrv!sZ$gi2h4Cinn!s4$!'^'+Q5B!$Q4::a!sL0!$26%F!'e#,!sc$!$P|0!sY1!$Py&5;!sB5!$Pc&!sB7!$P]&!sB&!s?,!$PW&!s?%O!$W9'O2S:beQ:beQ1{Q!u08!,$U>!&Zp$:c!,$V1!uV-!$U75:cO3S:d!$U:>!v'8!$S~&!tC&e!v9=!sB7!v9'!sB&!v95!s?%!v9/e!,Cn%1RQ1JO3S:fQ4L!s7'IQ1Ip-0!'d1$6Mi2i1bn0112i!u>'i2j1e!{`$jQ1wQ1!$\g$6Mg02=bS:gQ1!,BZ&9d!,<M-!$qT$9D!$tnE!$uk1!,CZ$f0O2i2k2H!#5p$ki2l1H!tV$lQ:f!tD,8s!tD5!%CS=!tD9?!tD'!}o%S:heQ:h!vX':d!,T>MQ9OO3O3S:iO2!thbQ:i!tf1!$qIB!x}%8mQ3u!x}$vQ3wg02>AS:jQ3XQ9NO1S:kQ3tQ8p!t%$1!y]-8mQ!,Sy2S:l!#8c%`!t-+!vN$!t0/Q57!sn/!sF&!sp2!tm;Q:jQ!t`$!wM,!sr%!tH$+01U!s|,A!s_0!'hU1CO3S:m!'Qj%!tY-B!tY5!$_b'!%Hd'!+k1'S:n!$}P':o!tw3!tA2EO3S:pO1!u4&B!u4'S:qO5S:r!t4&:o!vv6!$B'&:n!t3&:!'>I3C!s@,!$B'l!#Jr~!#Jr&n!#JYV7`!#;}0f0!'@e'p+02lO2S:!'cF$!#Jagu!#Ja~!#JaK!#JVD!$0L+MO2S:vO3S:w!'3f0:x!#KON5n!#KO%y!#KOS!'3c'!tY$z!'3c$:!'Hy&7!#Fa$S:|!#Kd3!x:2jO2S:}!x:k!s+$!#Kv'~!|2f!'3J6\O!%sgl;0!$a<~wQ5|!#Stm!s+$!'382;1!#Ow9u!#Ow$;2!#Ow/u!#Jz~!#JzK!#JoWwQ!'3'/7\O7S;3!#Kk`!}0$!&pMPn!#KkX!#Kh%zf1O2Q7aO2S;!-E`&:|!&2|-7`!#K}8!%m_/!}y,3\O3S;!%RP%!s+$!&3?j:uQ!}zh!$b_68!}zo6!$b\~cQ6fQ!$dZl!s+$!$b\2;7!#Uk5;!$JE/!}o~!}o~!}o-!$bV+:4O7S;8!}og!#V\N!}oc!$as$:7O2S;9!}p-!#Vo+!}p?h!}p6aO3S;!#W2v:re!#FR,!#Fo/!#FX5!sF1!#F^$0!#jR~!#jR|xO2S;;O3S;<!#jR\!sk$=!#fS1!#Fom;>!#Fo~!#FoJ!#F%P;<!#F%$;?!#F%S!#El';=!#El$;@!#jR4!#EZy;AQ;0Q!#AY;y!#AY%B!#AY/y!#6h~!#6hK!#@ha!wo%!#@hO!|B,!#5wP!#@V';@!#@V-;=!#eU9!#@;w;>Q;AQ;6Q!#<:8B!#<:/!xP~!xPO8!xPg!#;IN!xP\9!xP-!#;6+!xP=!#:swseO4i2m2Zs!tk$mi2n2Zm!s2$n!$wx$n20!#fw$1012!#g$%!#f30!#\3057!#[v%>!#_h35!#]C4S;C!%D8%!sv@Q9H!st-!sZ%!%Cj+!sa83XQ7s!#^n'!t5&@Q10Q6qQ3zO3S;Dp+01Uf0!#b<,p!%B|$}!sn$~p,1v!-2/%9NO1S;EO1O2S;!#m=-!sX%!-4n-Q43Q!sP'G!sP56Q1eQ47!sI$S;H!sG59!sG$:!sG&IO!-3h%Q!-3c':mO1S;JO1S;KQ!-3W&S;L!,|`'4BQ4?Q!-2k$!-2E&Q!-2@34DO3S;MO1S;N!t|%O!-2I&!z2$!-2D'!to0A!v<1;K!,oC24A!v+5!--I$!sM4!v%+J!#dr/!sD&!u~+!sD&!u{-;!wT$PQ!-6L34C!up<:pO1S;Q!#hA$!u]5!#f@,v!uY2P!#pF08v!uW5N!uW2!sK$!uU+N!#gI1v!uS-N!uS5QO1S;R!uS2!#fL+D!#fL';S!#fL';T!xaHFO3O1S;U!u|;O2!+Rn-C!v#2R!x34D!v%5U!xZ6D!v'-U!xZ4D!v,-U!v,4!u82G!u8%VO1!xl6F!u{HH!si%W!xyDp+04E!uX5V!uX6E!uX-!,{-34E!uX-V!x_5WO1S;X!uF6G!uFHI!uF%Y!uF9!z6,!yX+F!&6d3;Z!xY2X!{51;Z!u}5W!{Z3;Z!u{-!,yJ0!sB$!uy+W!uy5Y!x>4!t},H!t}3!v4HJ!v4%[!{QIG!uV5Y!xU6H!uX-!,po34H!uZ-[!{/CK!tn%\!{/8J!uYHL!si%]!xgB!y:$!u/-!,qe34I!u/-\!wc5]O1S;^!tu6K!tuHM!tu%_!tu7!z\6J!z\5`!z\2^!z72`!x+5]!z\4`!uy-]!z\2`!uw-]!uw5_!z\>L!z\XN!v2%a!z\IK!u1-_!x+4L!u3-a!z5CO!tG%b!z58N!u2HP!si%c!x>@!xg$!tg-b!vt5cO1S;d!tU6O!tUHQ!tU%e!tU5!yk6N!yk5f!yk2d!yF2f!yk5c!yk4f!w`-c!yk2f!uu-c!uu5e!yk>P!ykX!-g2&!yhFO!tj-e!yJCS!w0%gO1S;h!wv6R!tlHT!sl%i!wv6!$$A4Q!#@s+j!wy,k!wy2hO2S;lO5S;m!w>-k!x#5gO1O2S;nO5S;o!sQ1!x,+!uU$pO5S;q!sH1!vG+!sH$rO5S;s!x91i!x9-S;t!x<3!,IO'S;u!x?PU!x?'S;v!vQ1S;wO2S;xO2S;yO2!#by%;j!v?&;!$aU3Q!s@,!#bm$=!#bm~!#bm||O2S;zO3S;{!#bm\!sk$|!#}\4!#QN%!'w_&;!#_$kS;~!#c#~!#c#J!'0]P;{!#c#$<0!#c#S!'0]';|!#c#$<1!$%m7!w7-0O2S<!+2$wS<3!$%myjO2S<!'#ckS<5!$%p~!+695hO!+69~6S<6!#gL9}!#gL$<!&I;/3}O!#w6~!#w6K!'4z`!|<%!#gLP{!#azX!'4z'<1!#gL/!%Mf&!|y+!s+$!+3c;hO3S<!+2'$!#ggq~Q!}1h!$$|6FO2S<9!u'-!}1b:!$%#~!+275D!}1z!$%6&<;!#kz5<!&I//!|~q!'9P~!'9PA!}%&!'9Pn<1!'9PM}O!'9P9I!'9Pw;meQ9WQ;oQ;y!#D#+!#Fr$;!$kB3Q!s@,!#D#$9!#D#~!#D#u6UO3S<!$#c\1lO2S<!$#c2!#Cbm<>!#Cb~!#Cbx<!$#c%<?!#Cb\<!$#c%<!$#c5!#CPzAQ<5Q!#?=:42!#?=%!$#c/42!#?=~!#?=~!#?=/!$#cT<<!#?=b!$#c/<!#z9:!#>zw<>Q<AQ<:Q!#:g8!$#c/!xPq!#:g~!#:gB?!#:gt@!#:gL!,Lo$!#:g~!#:g1o!#:g$qQ;x!#:g,6Q1eQ;p!#:g5!s@'!#:g$5!#Wh~!#Wh{45O2S<CO3S<D!#:r[!sk%E!#:r}F!#:r~!#:ryD!%:?$<G!#:r]E!%:?$<H!#:r~!#:r0I!#:r?6!%:?$<J!#:r/6!#:r~!#:r~!#:r/G!#:rTD!#:rbH!#:r/E!#:r~!#:r3FQ<I!#:r<J!#:r/6!#:r~!#:r~!#:r2G!#:rtH!#:rM6!#:r~!#:r5q!#:r$sQ;w!#:r,9Q1eQ;r!#:r5!s@'!$o'~!$o't!#:r18O2O3S<K!#:o\8O2S<L!#:o}M!#:o~!#:oyK!#:o%N!#:o]!+n3%<O!#:o~!#:o0P!#:o?9!#:o%Q!#:o/9!#:o~!#:o~!#:o/N!#:oTK!#:obO!#:o/L!#:o~!#:o3MQ<P!#:o<Q!#:o/9!#:o~!#:o~!#:o2N!#:otO!#:oM9!#:o~!#:o5seQ10Q;t!'se$Q;u!$$I/;!+kI&!'t''S!sF3!#:x$2!$Ov$!~;g!x`3?!wq&!xe'!#6X?sQ5]Q5s!}Y+!w}9Q1|Q4!'6q$!'sVm<R!#=u~!#=u|!&3a$<S!#=u\>O2S<TO!#~?>4O!$t-l<U!#>+~!#>+ySQ8!za+!w>%AO2O3O3S<V!#>?]TQ8X!{2$AO2S<WO2S<X!#>J4;!$flx<Y!{Xf!$&Y6l!yDm!%,E~wQ5|Q!$+Ql!s+$!$&D1!#BE9?Q!xZ%Z!#BE/?!#BE~!#BE~!#BE/V!#BETS!#BEbX!#BE/T!$&APj!'&=/!#B]h@Q<RQ<UQ!|qh!$&A6H!|qu!%+<{!$+9l!s+$!$&+1!#F[6Z!#F[/?!#F[~!#F[~!#F[2V!#F[tX!#F[M?!#F[:K!#F[u@i2o2Ho!u0$!s+%7!%[2&i2p2T!'-5$pi2q2T!'UH$q!$o;'11!$o;1!sF$li2r2T!'D\$r!sREs2T!yK%s!sREt2T!,iN$t!sR=i2u1a!u[$ui2v2H!$q@$vQ;D!$KX+8m!$I@&!%\\/8m!$+V&G!s=3!#q+$H!s=3!#]O$!$mv%!$mT&Q8v!#Iu0!$m&9!s:%S<[eQ<[!$ph&7uQ!0#D/!tz,!$NI&!$pZ$PO1S<\!$SR2!u8+!$Nv+!sK9!$Np&<!$]_0!uK,4:!sB+!$R38!'KF/:mp!'2O$!'K67@O4Q9gO5!$NH$!$T_2!vL2!$O-6!t:0;Mp+04!0VB94!0VB14DO3!tG'!$U&:!s:%eQ9!,vD$!/@I+!ti$!/@GFQ5B!/6H3S<]!sF1!/,61S<^Q!-E^0!sL$!-tM'S<_!s@1!-lk'S<`!s@1!-eg0S<!%b|0!-_K+S<b!s@1!-Ye'S<c!s@1!-T]'S<d!s@1!-P3'S<!$yk0!-L?+S<f!s@1!-I%'S<g!uk7!-Cx'S<h!s=,!-Cy+S<iO2S<jO2S<kO2S<lO2S<mO2S<nO2S<oO2S<pO2S<qO2S<rO2S<sO2S<tO2S<uO2S<vO2!xL+fm!#T8%3!t;%p!'{|$WQ5?!,QK$!x_%Q2o!{`$!/RZ+!%_7+!--u0!0vn$!s$%S<wO4S<x!s[+f3f2O4S<y!'@}%!sx12PQ1YQ2VO1S<zO4S<{Q!sP:1Y!0CW$<|!tM,!0|E&S<}O4S<~!sb?CO1S=!-1$&5!%\5$=1O4S=2!s]?IO1S=3Q1YQ6EO1S=4O4S=5!sX?nO1S=6!t7&4i!t7%7O4S=8!s]>4=O1S=9!vy0!0{p$!sg%:O4S=;!tF?NO1S=<!sg&3O!s]%=O4S=>!s]>2BO1S=?!tF0!02C+S=@O4S=A!sg;3gQ4xO4S=B!uQ?tO1S=C!th'!0}3$=DO4S=E!s]>5!sM$F!s]'E!s]%GO4S=H!s]>1~O1S=IQ45O4S=J!sP%6M!#5D&!s$3Q!'Gz$45!'k]%f3Q<wO2O2f1!t'&!{2/4f3O4S=KO3g02?^S=L!tM$0!s+$!/[v%Q10f0f0i2w1pn200112w00012012:12:pB012jS=M!t$05f!yp$N!%,h$@Q10Q<wf4O3Q!t2=1!t,?O!t,06f!v,$Pf1!t,+!~'&f6O3!s827!s8+<w!s3$4L!s3%!sK$!vN'!+AL$f0!vN&!#As$S=Q!#`'C!'STV<CQ5]!#Xb%<wO2S=R!#Ev%S=!saB=RQ5]Q!sV+!#a#>!uQ&!t0&TQ1|Q<w!x~'!#a:%f8f0O6!#Bq&x2_!%pB$xf0O!%P]$l!s0,i2y3Hi!-GJ$yf0O1!zq,<{Q=K!{&/<~!s72=2!s735!s738!s73;!s73>!s73A!s73B!s73E!s73H!s73J!s7%!|c>!u]0N!u]3N!u]3N!u]3N!u]3N!u]3N!u]3N!u]3N!u]3N!u]3N!u]3N!u]3N!u]>!{p,5!{p%5!y@+!us-P!}x/=MQ<{!}K,7f6O4S=U!~R/z!}F$!sX,O!sX08f7O4S=V!}}-2Pf8!}f+2Pf9!}s,z!s3$!}s&zQ!}Q~!}Q+zO2S=W!#Z4G=W!}NU!1$?%<z!}K3:!}K,!}E=!}>8~!wj%!zN0P!zN3P!zN3P!zN3P!zN3P!zN3P!zN3P!zN3P!zN3P!zN3P!zN?!uJ0U!uJ3U!uJ3U!uJ3U!uJ3U!uJ3U!uJ3U!uJ3U!uJ3U!uJ3U!uJ3U!uJ<!|p,7!|p%7!|p4~Q=V!|p3~!|>,9f8O4S=X!|p/}!|>$!|p0!sX-:f9O4S=Y!|p-<|f:!|c,|f;!s3,}!s3$!|p&}!|p~!|p,}O2S=Z!|pIZ!|pU!&;E%<}!|p3<!|p[=2!wj%!z;0V!z;3V!z;3V!z;3V!z;3V!z;3V!z;3V!z;3V!z;3V!z;=!u70X!u73X!u73X!u73X!u73X!u73X!u73X!u73X!u73X!u73X!u7:!|J,9!|J%9!|J3=2Q=Y!|J2=2!{p,;f:O4S=[!|J-=1!{p$!|J/!sX/<f;O4S=\!|J-=0f<!|=+=0f=!s3,1!s3$!|J%=1!|J~!|J+=1O2S=]!|JI]!|JT=!,}h%=1!|J3>!|J\5!wj%!z$0Y!z$3Y!z$3Y!z$3Y!z$3Y!z$3Y!z$3Y!z$3Y!z$;!t|0[!t|3[!t|3[!t|3[!t|3[!t|3[!t|3[!t|3[!t|3[!t|8!{|,;!{|%;!{|45Q=\!{|35!{J,=f<O4S=^!{|/4!{J$!{|0!sX->f=O4S=_!{|/3f>!{o,3f?!s3,4!s3$!{|&4!{|~!{|,4O2S=!&N&H=`!{|U4!{|&4!{|3@!{|\8!wj%!ym0\!ym3\!ym3\!ym3\!ym3\!ym3\!ym3\!ym9!ti0^!ti3^!ti3^!ti3^!ti3^!ti3^!ti3^!ti3^!ti6!{V,=!{V%=!{V48Q=_!{V38!z|,?f>O4S=a!{V/7!z|$!{V0!sX-@f?O4S=b!{V/6f@!{I,6fA!s3,7!s3$!{V&7!{V~!{V,7O2S=c!{VIc!{VU!#F&$Q=7!{V3B!{V\;!wj%!yZ0_!yZ3_!yZ3_!yZ3_!yZ3_!yZ3_!yZ7!tV0a!tV3a!tV3a!tV3a!tV3a!tV3a!tV3a!tV4!{0,?!{0%?!{04;Q=b!{03;!zV,Af@O4S=d!{0/:!zV$!{00!sX-BfAO4S=e!{0/9fB!z{,9fC!s3,:!s3$!{0&:!{0~!{0,:O2S=!+tlH=f!{0U:!{0&:!{03D!{0\>!wj%!yG0b!yG3b!yG3b!yG3b!yG3b!yG5!tC0d!tC3d!tC3d!tC3d!tC3d!tC3d!tC2!zb,A!zb%A!zb4>Q=e!zb3>!z0,CfBO4S=g!zb/=!z0$!zb0!sX-DfCO4S=h!zb/<fD!zU,<fE!s3,=!s3$!zb&=!zb~!zb,=O2S=i!zbIi!zbU!#:v$Q==!zb3F!zb\A!wj%!y40e!y43e!y43e!y43e!y43!t00g!t03g!t03g!t03g!t03g!t00!z<,C!z<%C!z<4AQ=h!z<3A!yb,EfDO4S=j!z</@!yb$!z<0!sX-FfEO4S=k!z</?fF!z/,?fG!s3,@!s3$!z<&@!z<~!z<,@O2S=l!z<Il!z<U!$7e%=@!z<3H!z<\B!wj%!xy0h!xy3h!xy3h!xy1!su0j!su3j!su3j!su3j!su-!yn,E!yn%E!yn4BQ=k!yn3B!y<,GfFO4S=m!yn-4x!y<$!yn0!sX-HfGO4S=n!yn-3gfH!ya+3gfI!s3+4x!s3$!yn%4x!yn~!yn+4xO2S=o!ynIo!ynT4x!yn%4x!yn3J!yn\E!wj%!xf0k!xf3k!xf/!sb0m!sb3m!sb3m!sb+!yH,G!yH%G!yH4EQ=n!yH3E!xn,IfHO4S=p!#48-D!xn$!yH0!sX-JfIO4S=q!#48-CfJ!#4'+CfK!s3,D!s3$!#48%D!#48~!#48'DO2S=r!yHIr!#48TD!#48%D!yH3L!yH\H!wj%!xS0n!xS,!sO0p!sO3p!sO&!xz,I!xz%I!xz4HQ=q!xz3H!xH,KfJO4S=s!xz/G!xH$!xz0!sX-LfKO4S=t!xz/FfL!xm,FfM!s3,G!s3$!xz&G!xz~!xz,GO2S=u!xzIu!xzU!}+%Q=G!xz3N!xz\J!wj%6M!xg0JQ=s!s<$!xT,K!xT%K!xT4JQ=t!xT3J!wz,MfLO4!#8o-5!ww$!xQ0!sU-NfMO4!xN/IfN!xA,IfO!#8l+5!s3$!#8l%5!xN~5]Q<C!xC'=S!#87G5O2Q=T!wi-P!wiR6MQ!&x1%!wE$!$V^$fL!wE+!$0g%!sS$!&;O'002110!s3&!sF?1!sF31!sF~!sF~!sF~!sFd!x',2!x'%2!x'&!%+&&S!$B:%3O2S=vQ1!0m/5Q!0m&$4!#=P$S=w!%+T2DQ!s`%=w!%+T&!$Sm+!,9O~!|&-!,9O+=xQ6CO7S=y!$iS+!t<:!/CdTQ6T!,^p$=z!#62&!,9`\!w^%1O2S={f!vx$|Q6jQ!$nU&Q6k!w\%}!$W?,!$LT&!$WE4f!#iy$S=~f4!+zF+1p+02n!,9T'>0!w`q!/PmB!+Bq$!$;U+>1O!,9#C!/CvP=z!%U?$>2Q5!,8GZ!w]0f!|5$!#vd$S>!/BZ$f1!,8A-=}!%Un$>4!,8<D!$\%%45f4O2!w_4j!w_,5!$m\7R!$ci&!$lr/!%oQ6N!sP+!$k=?!~K%4O2S>6!%VK$>!%nb/>!%=,/!$aY,1!yM+4Q5KQ99!s/'8!#;8&!1/w$!yh&!,X}D!yh:=xQ!y;G!$arV!,b-$!,Yc%T!,YU$>8!#A_G5ZQ!,b9m!zj%!,7wO!#3v+!,/sQ!x#,1{Q={Q!{8%!x}$9?!+J{,3!#HE'|Q>4Q!,7@&9AQ=!%je%!{L>!,ah-f6!{K,3p+03W!{K'i2z!,6N$!$n&$z!s+$b!%0},>0Q>5!$lY62n!{n3!$ko$!%n642j!sP+!$j:<>!%m=/!{Y/!/Ye0!$iSS!#9j,!y-:!,H;Cb!x\4!#4uMB!/M13=|Q2of4!ua$eQ1WQ6Z!1'c&!#4`:!s+$C!#4f$1WQ>6!'KB$!vP$!#9S1!xH'!%0],!$[h$;TQ1WQ1j!$Qn$oQ=wO5!+X\$oi2{2Fq!s2${!#@L$!s+$7i2|1q!s1$|Q9WQ<]Q<v!#@3%5=!#4f$!&-W$>9Q!$`;,!#?r2?Q!sF2!#?x$f!%-W~!%-W>!#?KY;zO3S>:!#:l'!xsA!s[$!/[K,6Z!vI&;!xU1!+]%mS><!%-A~!%-AJ!#>kP>:!#>k%=Q!%--R!/[K'>;!#><%>!'Y=5!/-Hx>?!,yH>>9!#=_%@!#=_/!%EG~!%EGM!#;eU!/;f$!#=0O!,`-->A!#=3`!y2$!%'CO!}^,!%'CP!x1%7`Q1gQ1gf!/he%>B!//:$>!#px%!,ac%S>D!#:]&>!%'q->;O!%'qC!%%l-[O3S>E!tb$!%GSp><Q>?!,wb;>@!#<b/!z\u!#3A<!xt]!/kl'!#=KF!xt-!#3UD!#H_->B!#7T%!/_`$!s9&1lO2S>G!#K<'>G!#3~%HQ>F!xa&!+r4%!xL&O1S>I!xG-!%GHj<]eQ9WQ<^Q<u!#=$24fO2S>J!#=$AJ!#=$5b!#=$~!#=$u!#qR%!uf$KO3S>L!#=3\!sl%M!#=3}N!#=3~!#=3yL!#=3%O!#=3]M!|3&P!#=3~!#=30Q!#=3?J!#=3%R!#=3/J!#=3~!#=3K!#;pbO!#;pTL!#;pX!#;B+P!#;B/M!#;B8Q!#;#xNQ>Q!#;#<R!#;#/J!#;#~!#;#fO!#;#TL!#;#\!#5H$S!#;#$!#:t&>HQ>S!#:i+Q!#:\x^eQ9WQ4hQ<tQ1wQ9WQ<_Q<s!#:h3jO2S>TQ1oQ4l!#:b5!s@'!#:\$Z!#:\~!#:\|jO2O3S>U!#:Y]!vE$V!#:Y}W!#:Y~!#:YyU!#:Y%X!#:Y]V!#:Y%Y!#:Y~!#:Y0Z!#:Y?T!#:Y%[!#:Y/T!#:Y~!#:Y~!#:Y/X!#:YTU!#:YbY!#:Y/V!#:Y~!#:Y3WQ>Z!#:Y<[!#:Y/T!#:Y~!#:YfX!#:YTU!#:Y]jO2S>\!#:Y4\!#:Y~6O=Q<_!#N7$`Q<r!#:M3mO2S>]Q1oQ4o!#:M5!s@'!#:M$V!#:M~!#:M|m!#:M$^!#:M]!vE$_!#:M}`!#:M~!#:My^!#:M%a!#:M]_!#:M%b!#:M~!#:M0c!#:M?]!#:M%d!#:M/]!#:M~!#:M~!#:M/a!#:MT^!#:Mbb!#:M/_!#:M~!#:M3`Q>c!#:M<d!#:M/]!#:M~!#:Mfa!#:MT^!#:M]mO2S>e!#:M4e!#:M~6O=Q<`!#:M$aQ<q!#:M22MO2S>fQ!%Ws+!#:R5!sE0!#:W$R!#:W~!#:Wu:vO3S>g!#:O\!vG%h!#:O}i!#:O~!#:Oyg!#:O%j!#:O]h!#:O%k!#:O~!#:O0l!#:O?f!#:O%m!#:O/f!#:O~!#:O~!#:O/j!#:OTg!#:Obk!#:O/h!#:O~!#:O3iQ>l!#:O<m!#:O/f!#:O~!#:Ofj!#:OTg!#:O\!#5H$n!#:O4n!#:O~6O=Q<a!#:O$bQ<p!$313xO2S>oQ1oQ4?!#:J5!s@'!#:E$N!#:E~!#:Eu;;O3S>p!#:E\!v=%q!#:E}r!#:E~!#:Eyp!#:E%s!#:E]q!#:E%t!#:E~!#:E0u!#:E?o!#:E%v!#:E/o!#:E~!#:E~!#:E/s!#:ETp!#:Ebt!#:E/q!#:E~!#:E3rQ>u!#:E<v!#:E/o!#:E~!#:Efs!#:ETp!#:E\!#5H$w!#:E4w!#:E~6O=Q<b!#:E$cQ<o!#:E3pO2S>xQ1oQ4!0=C5!s@+!#:E$J!#Md~!#MdvXO3S>y!#:E]!v=$z!#:E}{!#:E~!#:Eyy!#:E%|!#:E]z!#:E%}!#:E~!#:E0~!#:E?x!#:E$?0!#:E/x!#:E~!#:E~!#:E/|!#:ETy!#:Eb}!#:E/z!#:E~!#:E3{Q>~!#:E;?0!#:E/x!#:E~!#:Ef|!#:ETy!#:E]pO2S?1!#:E3?1!#:E~6O=Q<!-'2$<dQ<n!#:E3FO2S?!&6<$!/1g3?Q!s@+!#:E$F!#:E~!#:Eu7~O3S?3!#:E]!v=$4!#:E|?5!#:E~!#:Ex?3!#:E$?6!#:E\?4!#:E$?7!#:E~!#:E/?8!#:E>?!'Gi%?9!#:E-?2!#:E~!#:E~!#:E-!wo%!#:EO!|C,!#:EY?7!#:E-?4!#:E~!#:E2?5Q?8!#:E<9!#:E-!xPv!#:Ep!x'%!#:EO!x'-!#:ETFO2S?:!#:E4:!#:E~6O=Q<d!#:E$eQ<m!#:E3gO2S?;Q1oQ49!#:E5!s@'!#:E$B!#Md~!#MdvFO3S?<!#:E]!v=$=!#:E}>!#:E~!#:Ey!'[0%??!#:E]!'[0%?@!#:E~!#:E0A!#:E?;!#:E%!'[0/?;!#:E~!#:E~!#:E/!'[0T?<!#:Eb!'[0/?=!#:E~!#:E3>Q?A!#:E<!'[0/!xPv!#:Eq?!#:ET<!#:E]gO2S?C!#:E4C!#:E~6O=Q<!-BA$<fQ<l!$/s3`O2S?DQ1oQ46!#:E5!s@'!#:E$>!#:E~!#:Eu5mO3S?E!#:E\!v=%F!#:E}G!#:E~!#:EyE!#:E%H!#:E]!1TI%?I!#:E~!#:E0J!#:E?D!#:E%K!#:E/D!#:E~!#:E~!#:E/H!#:ETE!#:EbI!#:E/F!#:E~!#:E3GQ?J!#:E<K!#:E/D!#:E~!#:EfH!#:ETE!#:E\!#5H$L!#:E4L!#:E~6O=Q<f!#:E$gQ<k!#Md3jO2S?MQ1oQ4!0y?5!s@+!#:E$:!#Md~!#MdvOO3S?N!#Md]!v=$O!#:E}P!#:E~!#:EyN!#:E%Q!#:E]O!#:E%R!#:E~!#:E0S!#:E?M!#:E%T!#:E/M!#:E~!#:E~!#:E/Q!#:ETN!#:EbR!#:E/O!#:E~!#:E3PQ?S!#:E<T!#:E/M!#:E~!#:EfQ!#:ETN!#Md]jO2S?U!#:E4U!#:E~6O=Q<g!$}['j!$}[&hQ<i!#:Q3PO2S?V!xB$0!#:Q5!s@'!'Yi%!#:Q~!#:Qu8AO3S?W!#:Q]!v=$X!#:Q}Y!#:Q~!#:QyW!#:Q%Z!#:Q]X!#:Q%[!#:Q~!#:Q0\!#:Q?V!#:Q%]!#:Q/V!#:Q~!#:Q~!#:Q/Z!#:QTW!#:Qb[!#:Q/X!#:Q~!#:Q3YQ?\!#:Q<]!#:Q/V!#:Q~!#:QfZ!#:QTW!#:Q]!}L$^!#:Q4^!#:Q~6O=Q<he!#:<253O2S?_!x,$5!#:<5!s@'!+$y~!+$yE!$}J_53O2O3S?`!#:D\!vE%a!#:D}b!#:D~!#:Dy`!#:D%c!#:D]a!#:D%d!#:D~!#:D0e!#:D?_!#:D%f!#:D/_!#:D~!#:D~!#:D/c!#:DT`!#:Dbd!#:D/a!#:D~!#:D3bQ?e!#:D<f!#:D/!/<]~!/<]f!x'%!#:DP`!#:D\!#5H$g!#:D4g!#:D~6O=Q<i!-<q/!s$5Q!4V6$Q5BO2S?heQ!s&'!2lg&Q5?Q!2lX+!#;0&>O2O2O2g02@;S?iQ1p!0,+$f1Q?i!/cd$4AQ1_f1p+01T!'`A$O5!/i@%D!s+$EQ4DQ5B!sv&3e!s5&!4WT%S?jeQ!s&'!t[+!2E9'!ta-2NO2O2Q!tTDS!tT@!4Xc/S?keQ!s&/!tO,T!tO6X!tOIR!tOA!t$'2WO3S?leQ!s&/!tO,f!tO6i!tOIQ!tOA!4[14S?meQ!s&/!tU+!%fL+!tU-a!tUIP!tU@!'sG+`O3S?neQ!s&-g02ADS?o!zr$6p!0,-&!-k2~!-k2K\!#=CF5dQ8}!#=00!19'l?!u~~!u~A!+'q,7L!u~G7P!0L`&!2>L$?q!2N%2!2>02!-/Jn?r!#:h;6!4g704fO2S?s!#7Y$3!+=$$!#:yl!&2k^!#E'E6DQ7JO3S?tQ!%{x-S?u!#A1B!2lFC!t-'!#]J$v!#<=/!#@mJ!s+$!2'=0?qQ>CO2S?wQ2of3!#<4$f2!#ON%xQ6[!#A&8!s+$!'vF+!ww$!,xN+!%z},!13su!y[E=@O2S?y!y[%!4oS:!s%3~!'bf&!s$,S?zO2S?{!zD~!zDS!yan!#Po$?z!#Po$|!yih!y^3!v_%}!y^Ly!y^~!y^4!#:u'!#V-$1^Q1fQ?pQ?r!#M{;5jQ!#4K,1!/S?~!/S?L!#H`W!/t]0!yIBnQ!&1K1?~!#O3_!/v'%!zH'>K!08x'!u+Bv!s^$!#O>Y!#MQ%q!'gt%Q5x!&1A%@!sB'5z!zu%4fO!&YV$Q?x!/U_;!#;v,!&Ny-3VO3S@1!zl-!#Oyg!zK:!#5;%?{!zK~!zKP!y0q=l!y0K|!y0_!xo4=!2{h'?}!/[P<!xTup+01MO<O<Q!4}p%6pQ5BO3S@2eQ@2e!s='7t!s=$eOIi2}4Res!-2z$}!3DG658p+04=O!+'K8=!+'K1@!3D:9>!3D:4ei2~4F10!+3r$~i303F88pB0130!+2S&1!&cK$!+3#4313F16!sS$1!+3TC323F2!t5$32!sSE33F4!s3$33!tUE42F!u%%4!t#E53F4!sS%5!t#E63F3!}E$36!sSE73F5!v'%7!sSE84F11!t%%8!u'E93F6!vY%9!sSE:3F9!tV%:!sSE;3F8!w-%;!sSE<3F7!u&%<!sSE=4F12!t%%=!sTE>3Fsv!sS$>!v[=i3?3Chh!sM$?i3@4Cstp!s4$@!t0+0!t0;A4Ccal!sT$A!t^EB4Ctot!sT$B!sTC!s+$g!sLHh!tHEC4Cin!uL%C!sT=i3D4MincpB213Di3E4Hlen!s4$E!sb$D!s+$E!v6?212ui3F4Marr!sT$Fi3G3MmC!s3$Gi3H3MmW!s3$Hi3I3MmS!s3$Ii3J3MmZ!s3$Ji3K3MmF!s3$Ki3L3Mf!st%Li3M4Mtab!s4$Mi3N3Mzs!s3$Ni3O4M!u]'Oi3P4Mctx!s4$Pi3Q4Mrng!s4$Qi3R3Mn!sA%Ri3S3M!'{f$3Si3T3Mwc!s3$Ti3U4Mw!sA&Ui3V3Mw!y?%Vi3W3Mw!tG%Wi3X5Mlas!xI%Xi3Y5Mmode!s5$Yi3Z4Mrod!s4$ZfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!69U$f0OEi3[6bm_rodi3\7bm_modei3]7bm_lasti3^8bm_wsizei3_!s2$havei3`9bm_windowi3a6!s3%i3b5bm_ini3c7bm_nexti3d8!s:$rngi3e6bm_ctxi3f6!s<$pi3g5bm_zsi3h7bm_tabsi3i5bm_fri3j8bm_map_fi3k!s2'Zi3l!s2'Si3m!s2'Wi3n!s2'Ci3o7bm_arrsn4!y\%!ya%E113[13\13]13^13_13`13a13b13c13d13e13f13g13h13i13j13k13l13m13n13oi3p3CI3!w5$pi3q3CI!#3f$q!~-Er3CI1!sS$r!sS=i3s3CW!t/%si3t3CW!t/%t!t/Eu3CW!t/%u!t/?v3CC!t/%vi3w3CC!t/%w!t/Ex3CC!t/%x!t/?y3CS!t/%yi3z3CS!t/%z!t/E{3CS!t/%{!#3P>|3CZ!t/%|i3}3CZ!t/%}!t/E~3CZ!t/%~!u8>404Csp4pB0140i414Csp!t>$41!t1D424Cs!3Ap$42!sTE34Cs!3BT$4!#>vB0i443DNW!sS$4i453DNC!s3$5i463DNS!s3$6i473DNZ!s3$7i483DNf!s3$8!sm$xi493N!{&%49!tpE:3N!{J%4:!sSE;3N!{J%4!#=4=i4<6bx_NIN!sP$<i4=2O!uM%=i4>2O!u?%>i4?2O!uX%?i4@2O!uJ%@i4A3DI!sW%Ai4B3DI!sL%Bi4C3DI!se%Ci4D3DI!sZ%Di4E3DI!u~%Ei4F2CI!s2$Fi4G3DC!ss%Gi4H3DS!s3%Hi4I3DS!t$%Ii4J3DZ!s@%Ji4K3DZ!s@%Ki4L3DZ!tB%Li4M3Df!sM%Mi4N3Df!sM%Ni4O3Df!sM%Oi4P3Df!ti%Pi4Q2!tO&Qi4R2C!sX%Ri4S2C!sW%Si4T2C!sV%Ti4U3Csp!s3$Ui4V4Cret!s4$VfPfOfNfMfLfKfJfIfHfGfFfE!#8gMQi4W6bx_reti4X5bx_spi4Y5bx_ZPi4Z4bx_Si4[5bx_CPi4\4bx_Wi4]!6$S$fZi4^!s1&Si4_!s1&Ci4`!s1&Wi4a!s1%ZSi4b!s1&Ci4c!s1&Wi4d!s1%SCi4e!s1&Wi4f!s1%CWi4g6bx_INPi4h!s;%Ifi4i!s1&Zi4j!s1&Si4k!s1&Ci4l!s1&Wi4m6bx_o_Zi4n!s0%Ci4o!s0%Si4p!s0%Wn1!{P+Q114W14X14Y14Z14[14\14]14^14_14`14a14b14c14d14e14f14g14h14i14j14k14l14m14n14o14p14<12512412312212!6$-$2128i4q3Hne!xA$qi4r3Hbi!s3$ri4s3Hh!||$4si4t2HM!s2$ti4u2bs!s2$ui4v1!s=%vi4w2I!sU%wpB012io").
Qed.
End Pull.

(** ** PULLBYTE's run (have <> 0): one byte off the unread input; the machine's next (FR + 128) moves with it *)
Definition pull1 (w : iw) : iw :=
  wset_r w (mkIR (ir_next (w_r w) + 1) (wrap32 (ir_have (w_r w) - 1)) (ir_put (w_r w)) (ir_left (w_r w))
                 (wrap64 (ir_hold (w_r w) + shl64 (arr_get (ic_input (w_c w)) (ir_next (w_r w))) (ir_bits (w_r w))))
                 (wrap32 (ir_bits (w_r w) + 8)) (ir_in (w_r w)) (ir_out (w_r w)) (ir_ret (w_r w))).

Section Pull1.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_pull1 : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> 0 < ir_have (w_r (b_w b)) ->
    IBMEM v (bset_w b (pull1 (b_w b))) I0
      (wbytes M (zw (bc_sp v - IB_FRAME + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
  Proof.
    intros b I0 M HM Hh.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    set (M' := wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
    assert (HA : agree_out [(bc_sp v - 240 + 128, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia|].
      rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia. }
    assert (HMm : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6P_LO <= bv_unsigned x < ROD6P_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6P_LO, ROD6P_HI in Hx. cbn [in_franges]. clear - Hx Csp1. lia. }
    assert (DjS : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 -> disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfS. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 -> disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNf DIf. lia. }
    assert (DjF : forall a n, (bc_sp v - 240 <= a /\ a + n <= bc_sp v - 240 + 128)
                              \/ (bc_sp v - 240 + 136 <= a /\ a + n <= bc_sp v) ->
                  disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    assert (Hh1 : wrap32 (ir_have (w_r (b_w b)) - 1) = ir_have (w_r (b_w b)) - 1) by (apply wrap32_id; lia).
    constructor; cbn [b_w bset_w b_i b_o pull1 w_s w_c w_r wset_r ir_next ir_have]; rewrite ?Hh1;
      try unfold IB_FRAME in *; fold M'.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - intros j Hj. cbv beta. pose proof (Min (j + 1) ltac:(lia)) as Mj. cbv beta in Mj.
      replace (I0 + (ir_next (w_r (b_w b)) + 1) + 1 * j) with (I0 + ir_next (w_r (b_w b)) + 1 * (j + 1)) by lia.
      replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (j + 1)) by lia.
      eapply cell_agree_out; [exact HA | apply DjI; lia | lia | lia | exact Mj].
    - subst M'. rewrite Z.add_assoc. apply cell_write_same; lia.
    - split; lia.
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs).
      split; eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zm
                                     | exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o Ho)].
    - eapply ibframe_agree; [unfold IB_FRAME in *; lia | lia | exact HA | intros a n Ha; apply DjF; unfold IB_FRAME in *; lia | exact Mfr].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.

  (* the same store at FR + 128, for any new (next, have, input) over the same memory: a new I0' places them *)
  Lemma ibmem_nx : forall (b : ibst) (I0 I0' : Z) (M : word -> option byte) (w' : iw),
    IBMEM v b I0 M ->
    w_s w' = w_s (b_w b) -> ic_msg (w_c w') = ic_msg (w_c (b_w b)) ->
    cells DPImg.psegs M (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    0 <= ir_have (w_r w') ->
    (ir_have (w_r w') = 0
     \/ (bc_NIN v <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= bc_NIN v + bc_NN v)
     \/ (bc_INP v <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= bc_INP v + bc_INN v)) ->
    IBMEM v (bset_w b w') I0'
      (wbytes M (zw (bc_sp v - IB_FRAME + 128)) (Z_to_le_bytes 8 (I0' + ir_next (w_r w')))).
  Proof.
    intros b I0 I0' M w' HM Es Ems Hin Hh0 Hrng.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    set (M' := wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0' + ir_next (w_r w')))).
    assert (HA : agree_out [(bc_sp v - 240 + 128, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia|].
      rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia. }
    assert (HMm : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6P_LO <= bv_unsigned x < ROD6P_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6P_LO, ROD6P_HI in Hx. cbn [in_franges]. clear - Hx Csp1. lia. }
    assert (DjS : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 -> disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfS. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 -> disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNf DIf. lia. }
    assert (DjF : forall a n, (bc_sp v - 240 <= a /\ a + n <= bc_sp v - 240 + 128)
                              \/ (bc_sp v - 240 + 136 <= a /\ a + n <= bc_sp v) ->
                  disj_franges [(bc_sp v - 240 + 128, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    clear Min Mnx Mrng.
    constructor; cbn [b_w bset_w b_i b_o]; rewrite ?Es, ?Ems; try unfold IB_FRAME in *; fold M'.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - destruct Hrng as [H0|Hr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hin].
    - subst M'. apply cell_write_same; lia.
    - split; [exact Hh0 | exact Hrng].
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs).
      split; eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zm
                                     | exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o Ho)].
    - eapply ibframe_agree; [unfold IB_FRAME in *; lia | lia | exact HA | intros a n Ha; apply DjF; unfold IB_FRAME in *; lia | exact Mfr].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.

  (** in() answered 0: next = Z_NULL, have = 0, ret = rc (the walk's state at the in_fail exit) *)
  Lemma ibmem_null : forall (b : ibst) (I0 : Z) (M : word -> option byte) (rc : Z),
    IBMEM v b I0 M ->
    IBMEM v (bset_w b (set_ret (null_in (b_w b)) rc)) 0
      (wbytes M (zw (bc_sp v - IB_FRAME + 128)) (Z_to_le_bytes 8 0)).
  Proof.
    intros b I0 M rc HM.
    exact (ibmem_nx b I0 0 M (set_ret (null_in (b_w b)) rc) HM eq_refl eq_refl
             ltac:(intros j Hj; cbn in Hj; lia) ltac:(cbn; lia) ltac:(left; reflexivity)).
  Qed.
End Pull1.

(** ** The walk's memory across an arm's state writes: mode / last (S + 8 .. 16), the code tables (S + 120 .. 128)
    and the message (ZP + 48 .. 56) take their new values; every other cell is kept *)
Definition ib_updF (v : ibcv) : franges := [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)].

Section Upd.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_upd : forall (b : ibst) (I0 : Z) (M M' : word -> option byte) (w' : iw),
    IBMEM v b I0 M -> agree_out (ib_updF v) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    ir_next (w_r w') = ir_next (w_r (b_w b)) -> ir_have (w_r w') = ir_have (w_r (b_w b)) ->
    ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    is_wsize (w_s w') = is_wsize (w_s (b_w b)) -> is_whave (w_s w') = is_whave (w_s (b_w b)) ->
    is_window (w_s w') = is_window (w_s (b_w b)) ->
    cell DPImg.psegs M' (bc_S v + 8) 4 (is_mode (w_s w')) -> cell DPImg.psegs M' (bc_S v + 12) 4 (is_last (w_s w')) ->
    cell DPImg.psegs M' (bc_ZP v + 48) 8 (ib_msg_addr (ic_msg (w_c w'))) ->
    (is_mode (w_s w') = LEN ->
       cell DPImg.psegs M' (bc_S v + 120) 8 (ib_codeptr v (is_lencode (w_s w')))
       /\ cell DPImg.psegs M' (bc_S v + 128) 8 (ib_codeptr v (is_distcode (w_s w')))
       /\ cell DPImg.psegs M' (bc_S v + 136) 4 (is_lenbits (w_s w'))
       /\ cell DPImg.psegs M' (bc_S v + 140) 4 (is_distbits (w_s w'))
       /\ (forall o, is_lencode (w_s w') = CDyn o ->
                    cells DPImg.psegs M' (bc_S v + 1384) 4 4 1444 (arr_get (is_codes (w_s w'))))) ->
    (is_lens (w_s w') = is_lens (w_s (b_w b)) /\ is_work (w_s w') = is_work (w_s (b_w b))
     /\ is_codes (w_s w') = is_codes (w_s (b_w b)) /\ is_wnext (w_s w') = is_wnext (w_s (b_w b))
     /\ is_sane (w_s w') = is_sane (w_s (b_w b))) ->
    IBMEM v (bset_w b w') I0 M'.
  Proof.
    intros b I0 M M' w' HM HA HMm Hnx Hhv Hin Hws Hwh Hwin Cm Cl Cz Ct (Ea1 & Ea2 & Ea3 & Ea4 & Ea5).
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold ib_updF in HA.
    (* every disjointness from the three written ranges, each with only the separations it needs *)
    assert (Rod : forall x : word, ROD6P_LO <= bv_unsigned x < ROD6P_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6P_LO, ROD6P_HI in Hx. cbn [in_franges]. clear - Hx CS1 CS2 OS CZ1 OZ. lia. }
    assert (DjS : forall a n, (bc_S v + 16 <= a /\ a + n <= bc_S v + 120) \/ (bc_S v + 144 <= a /\ a + n <= bc_S v + 7176) ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DZS. lia. }
    assert (DjF : forall a n, bc_sp v - 240 <= a -> a + n <= bc_sp v ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. unfold IB_FRAME in DfS, DfZ. clear - H1 H2 Hx DfS DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DSC DZC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DSW DZW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNS DNZ DIS DIZ. lia. }
    assert (DjZ : disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] (bc_ZP v + 56) 8).
    { intros x Hx. cbn [in_franges]. clear - Hx DZS. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    unfold IB_FRAME in *.
    constructor; cbn [b_w bset_w b_i b_o]; rewrite ?Hnx, ?Hhv, ?Hin, ?Hws, ?Hwh, ?Hwin; try unfold IB_FRAME in *.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - exact Cm.
    - exact Cl.
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - destruct Mrng1 as [H0|Mr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Min].
    - eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Mnx].
    - split; [exact Mrng0 | exact Mrng1].
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs). split; [exact Cz|].
      eapply cell_agree_out; [exact HA | exact DjZ | lia | lia | exact Zs].
    - exact Ct.
    - eapply ibframe_agree; [unfold IB_FRAME in *; lia | lia | exact HA | intros a n Ha; apply DjF; unfold IB_FRAME in *; lia | exact Mfr].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - apply (ibarrs_same v _ _ _ Ea1 Ea2 Ea3 Ea4 Ea5).
      eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; left; lia | apply DjS; right; lia | exact Marr].
  Qed.

  (* ib_mframe: closed under composition; one store inside the frame, the state, the z_stream, the ctx or the
     window keeps it *)
  Lemma ib_mframe_refl : forall M, ib_mframe v M M.
  Proof. intros M. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.
  Lemma ib_mframe_trans : forall M1 M2 M3, ib_mframe v M1 M2 -> ib_mframe v M2 M3 -> ib_mframe v M1 M3.
  Proof.
    intros M1 M2 M3 [G1 A1] [G2 A2]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x X1 X2 X3 X4 X5. rewrite (A2 x X1 X2 X3 X4 X5). exact (A1 x X1 X2 X3 X4 X5).
  Qed.
  Lemma ib_mframe_w : forall M (a : Z) bs, 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (bc_sp v - IB_FRAME <= a /\ a + Z.of_nat (length bs) <= bc_sp v)
    \/ (bc_S v <= a /\ a + Z.of_nat (length bs) <= bc_S v + 7176)
    \/ (bc_ZP v <= a /\ a + Z.of_nat (length bs) <= bc_ZP v + 56)
    \/ (bc_CP v + 12 <= a /\ a + Z.of_nat (length bs) <= bc_CP v + 36)
    \/ (bc_CP v + 40 <= a /\ a + Z.of_nat (length bs) <= bc_CP v + 48)
    \/ (bc_W v <= a /\ a + Z.of_nat (length bs) <= bc_W v + bc_WN v) ->
    ib_mframe v M (wbytes M (zw a) bs).
  Proof.
    intros M a bs H0 H1 Hin. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x X1 X2 X3 X4 X5. apply wbytes_inside; [exact H0 | exact H1|]. unfold IB_FRAME in *. lia.
  Qed.
End Upd.
End FXG.
