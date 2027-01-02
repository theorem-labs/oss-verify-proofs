                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u TrApi6u CompressBlk6u_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SendTree6u_1 () := KReplay.lz_vm "#$wNC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3addC:!vL[ZlibSpec6zmodel9TreeModel4toffC<!s~Z4D17b3D6U<SendTree6u_13FXG4Walk4PURE!v:_7BitsLib2BR!ur\!tr+6Segs6u8s6u_segs!zT83and00!w/mSend!w/%BINVI!s~k<DeflateState7tree_i!u-o6ZIface3arrC!u&~fc!t+~_dlI!~S?!vLt7arr_len!uJy>ds_pending_buf!~jv9!vT$len!|%92ex!#7q39Datatypes6option00I!#7yZ6CatSim6msteps!#8jgmkst!#3?k7s6u_rom!#6+z2CI!t%{5HREGS!#;I?!#;g@3!{:y3LenC!yh;3fst!v/|cnts0!tI=snd!tI|FRAMEK!tI;4list02!#?[@;bv_unsigned!spB1!#<n^6MemRel6mapped!#@&<sub!~w<4bool00!tU_9!#AY$Tac6reg_in!wb|CLOBIK!uAA2!u~<2le!|6y;ds_bi_valid!t0y9!t0%buf!uT>t!xp=pow!tgy:!#;=+!#Dxf3BRH!sn_8DSLayout8dsl_SIZE!sth=p!#=r-!#<m8or!|Ta!~'&;sub_franges!vpg6BR_out!u}h;dsl_scalars!swh:dsl_array!svi9dsl!wp$A!wPf9!s7$!v[$!#KQ7notK!#BMB2!x1g8BR_cells!uKf4cell!u,<3nat!#St3!sE2!#:Pf5!uE%!#IWvge!{R`7TreeMem9!zT%_dl!#I@u5tsize!tuofcK!#Qr~d03!#9R;>pow_pos_nonneg!#5s7!#ZI$0!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uV$!#L\=!#B:$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#LG-!uq81!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#b-72eq!t\?bool!t\8!t:-=!t:0C!yw<4find!#9L78eq_ind_!#Zvy=ds_bl_!#Yv%!#D^<mul!#TGd:TreesApi6u:call_frame!#cT{Htt!#Ir<6modulo!uKe7Tr!uH$6ubt_S8!sws1!swm7ubt_pb!sxn8ubt_win1!#Hqhp_wind!#K`]!to49ubt_strm!tpi6p!ss$!tnv8!#^|d9u64_rangeC3!#W3$7tactics<f_equal_help!#4359SatDivModCZ_mod!#<h%!s,&!#8$D4!#;bE8!sJF5!sJF3!#9<H!sMJ5!x9e?CompressBlk6u_18pb_smal!#DVl;LmatchModel2pb!#6-z3HT2!#oWx=d!s3%_state!#Rt`!#Lr&;BR_st_other!#|z:?!s<26BvBase=Z_to_le_bytesK!#=W?!#E6/2!ykD5Psatz06!sOK2!tLN!#Av6!#Ev+3!sD@1I!#O%?!#HW<6of_nat!~bE7!#es;6length!#57[7CatExecD!sn%_!x+C!#3826!z,g@!#Y|,_mono!uEd6w!u7&!#EP7x!#EP3!#{6,1!#o9{GI!#T{e>!s7$_out_ref!#w{,5Lists7ListDef6Forall!#^cg@cell_write!~q&;!v@tB!t2-same_a!#[5,!uQ92!sGC!#Y2f=!#l\$_!yf%!~$<8eqb_spec!~i<7reflec!~m?3eq!#mP=prod00K!sFA1I!ui_!#mp$8sidecond!ySb!st'c_deno!#[n_!#oZ+3mkE!#tX<app!t5i6NoVals!#>L{stF!v-jF0'K!xbo1K!$<&?5Instr;branch_!sX$2!tN_!$7W,4expr0;!stp!tjq!v:U3!wbp!stg6region01!thp5!w-p>!w-T!#89_!$>s-ed!#E4J5!sOK7!#CfD!#M@u9pb_read4m!#R[d3rdn!#q3C1!#JGRbytes_le_to_Z!vkK4!vk>3Po!#>3b!xx%9scs!#:Sn=!#?w$_of_rev!|9p3!tpi7pins_okI!tjo!$2q,!#C#03nth!sB,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#BG;;le_preorder!#BO;:comparison!#BU=!sL/2!#43jvv!xDi8vb_goa!#xJm!#X|-8pb!#^P%!#j[~!$FY&!vyi3vf1!vzjf!vz'!}7irg!su$I!#=xl!#I4f7flat_ok!sqf6sok_ok!#8tJ>Riscv!sE+8store!tXb!w5,>symex_!s{+!#9K4;Zify!#48+w_iff_rev!#|`2Peano2le!#yk7!sk/5mkre!#rc34Znat5Nat2Z6inj_le!smB7!tZ&!sMB9and_morph!#uO8!uD%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v@Eapp!#^l<to_na!#=%i8!|~&!}uj;!yf&ou!$Fj|3stC!#I'e9sym!#gR%1!#?qo=!#4jfsentry00K!srm!#Xbf!vS-!#6Uf3run!z7j!uZ$!ti%!$Z?=N00!$Ls@5bv_eq!#9$fregs!#9$j_reg!#<Ojchanged!stjsr_pins!u\f5sr_id!vMginv!w?i4s_pc!snf9mem!#M^d!vF+_log!$Qc{KREGS!$2C;tra!x[h6s!$A&$!#g%;ltb!z`i:!$U3$_sub!#q}E7!$>G75False00!v586eq_sym!#=E<ltb_lt!sb<ind".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma tree_dl_set_bi_buf : forall s j t', tree_dl (set_bi_buf s j) t' = tree_dl s t'.
Proof. intros s j [| |]; reflexivity. Qed.
Lemma tree_fc_set_bi_buf : forall s j t', tree_fc (set_bi_buf s j) t' = tree_fc s t'.
Proof. intros s j [| |]; reflexivity. Qed.

Lemma mod16_congr : forall a b, a = b -> a mod 2 ^ 16 = b mod 2 ^ 16.
Proof. intros a b ->. reflexivity. Qed.
(* [comment removed for export] *)
Lemma mod16_up : forall a b, a = b + 65536 -> a mod 2 ^ 16 = b mod 2 ^ 16.
Proof. intros a b ->. change 65536 with (1 * 2 ^ 16). rewrite Z.mod_add by lia. reflexivity. Qed.
Lemma wrap16_id' : forall v x, v = x -> 0 <= x < 2 ^ 16 -> v = wrap16 x.
Proof. intros v x -> Hx. symmetry. apply wrap16_id. exact Hx. Qed.
Lemma land16_mod : forall a, Z.land a 65535 = a mod 2 ^ 16.
Proof. intros a. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.
Lemma land16_range : forall a, 0 <= Z.land a 65535 < 2 ^ 16.
Proof. intros a. rewrite land16_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma land16_wrap16 : forall a v, a mod 2 ^ 16 = v mod 2 ^ 16 -> Z.land a 65535 = wrap16 v.
Proof. intros a v E. rewrite land16_mod, wrap16_mod'. exact E. Qed.

Lemma zaluw_u64 : forall op a b, 0 <= zaluw op a b < 2 ^ 64.
Proof. intros. unfold zaluw. apply u64_range. Qed.

Lemma cell_write_same_at : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6u_segs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w v -> Ha Hw. apply cell_write_same; assumption. Qed.

(* [comment removed for export] *)
Lemma lxor_eqb : forall a b, (Z.lxor a b =? 0) = (a =? b).
Proof.
  intros a b. destruct (Z.eqb_spec a b) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.eqb_neq. intros E. apply NE. apply Z.lxor_eq_0_iff. exact E.
Qed.

(* [comment removed for export] *)
Lemma lxor_ltb1 : forall a b, 0 <= a -> 0 <= b -> (Z.lxor a b <? 1) = (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)).
    assert (Z.lxor a b <> 0) by (intros E; apply NE; apply Z.lxor_eq_0_iff; exact E). lia.
Qed.


(* [comment removed for export] *)
Lemma srl_eq'u : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (0 - bv + 16)) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof.
  intros v value bv Hv Ev Hbv. replace (0 - bv + 16) with (16 - bv) by lia.
  rewrite zaluw_srl_small by lia. rewrite <- Ev. rewrite Z.shiftr_div_pow2 by (unfold Buf_size; lia). unfold Buf_size.
  assert (Hp : 1 <= 2 ^ (16 - bv)) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  assert (H0 : 0 <= v / 2 ^ (16 - bv)) by (apply Z.div_pos; lia).
  assert (H1 : v / 2 ^ (16 - bv) <= v) by (apply Z.div_le_upper_bound; [lia|]; nia).
  apply Z.mod_small. lia.
Qed.

(* [comment removed for export] *)
Lemma mod2_of_mod8 : forall a b, a mod 8 = 0 -> b mod 2 = 0 -> (a + b) mod 2 = 0.
Proof.
  intros a b Ha Hb.
  pose proof (Z.div_mod a 8 ltac:(lia)) as Ea. pose proof (Z.div_mod b 2 ltac:(lia)) as Eb.
  rewrite Ha, Z.add_0_r in Ea. rewrite Hb, Z.add_0_r in Eb.
  rewrite Ea, Eb. replace (8 * (a / 8) + 2 * (b / 2)) with ((4 * (a / 8) + b / 2) * 2) by lia.
  apply Z_mod_mult.
Qed.

(* [comment removed for export] *)
Lemma srl_check0u : forall v bv, 0 <= v < 2 ^ 15 -> 0 <= bv <= 16 -> zaluw ALU_SRL v (Z.lxor bv (-1)) = 0.
Proof.
  intros v bv Hv Hbv. unfold zaluw. rewrite zw_srlw.
  rewrite Z.lxor_m1_r. unfold Z.lnot.
  replace (Z.pred (- bv)) with ((31 - bv) + (-1) * 32) by lia. rewrite Z.mod_add by lia.
  rewrite (Z.mod_small (31 - bv)) by lia. rewrite (Z.mod_small v) by lia.
  rewrite Z.div_small; [rewrite (szwrap_small 32); [apply u_zw_small; lia | lia | change (2 ^ (32 - 1)) with 2147483648; lia]|].
  split; [lia|]. eapply Z.lt_le_trans; [apply (proj2 Hv)|]. apply Z.pow_le_mono_r; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record STH (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (mc : Z) : Prop := {
  sth_ret : ret_ok ra;
  sth_L : BRH F S p PBL;
  sth_fr : call_frame F mem S (p_pending_buf p) PBL sp 112;
  sth_br : BR6u F mem0 S p PBL mem ds;
  sth_t : t = TL \/ t = TD;
  sth_mc : 0 <= mc /\ mc + 1 < tsize t;
  sth_len : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15;
  sth_dl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536;
  (* [comment removed for export] *)
  sth_bc : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15;
  sth_bl : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16;
  sth_binv : BINV PBL ds;
  sth_pbl : 0 < PBL;
  sth_ub : UBT S p }.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 112).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).
(* [comment removed for export] *)
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STH F mem0 mem S p PBL ds ra sp t mc.

Let Hret : ret_ok ra := sth_ret _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := sth_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hfr112 : call_frame F mem S PB PBL sp 112 := sth_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := sth_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sth_t _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := sth_mc _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := sth_len _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 := sth_dl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15 := sth_bc _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 := sth_bl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := sth_binv _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := sth_pbl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := sth_ub _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 112 <= sp <= 2 ^ 63 := proj1 Hfr112.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
Lemma Htt2 : toff t + 4 * tsize t <= 2748 /\ tsize t <= 573 /\ toff t mod 2 = 0.
Proof. destruct Ht as [-> | ->]; cbn [toff tsize]; (split; [lia | split; [lia | reflexivity]]). Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition PURE (s : deflate_state) : Prop :=
  BINV PBL s
  /\ (forall t', tree_fc s t' = tree_fc ds t') /\ (forall t', tree_dl s t' = tree_dl ds t')
  /\ arr_len (ds_pending_buf s) = PBL /\ tree_lens s.

(* [comment removed for export] *)
Definition GI : franges := [(S, 5968); (PB, PBL)].

Definition CI (m0 m : word -> option byte) (s : deflate_state) : Prop :=
  BRm m s /\ PURE s /\ agree_out GI m0 m.

Lemma PURE_send : forall s v l, PURE s -> 0 <= l <= 16 -> sb_room PBL s l -> PURE (send_bits s v l).
Proof.
  intros s v l (P1 & P2 & P3 & P4 & P5) Hl Hr. unfold PURE.
  split; [apply send_bits_BINV; assumption|].
  split; [intros t'; rewrite sb_tree_fc; apply P2|]. split; [intros t'; rewrite sb_tree_dl; apply P3|].
  split; [rewrite sb_pbl; exact P4 | apply sb_lens; exact P5].
Qed.

Lemma PURE_Len : forall s i, PURE s -> Len s t i = L i.
Proof. intros s i (_ & _ & P3 & _). unfold Len. rewrite P3. reflexivity. Qed.
Lemma PURE_blc : forall s c, PURE s -> blc s c = (BC c, BL c).
Proof. intros s c (_ & P2 & P3 & _). unfold blc, Code, Len. rewrite P2, P3. reflexivity. Qed.

(* [comment removed for export] *)
Definition RBr (r : reg) (R : bvmap 5 word) (s : deflate_state) : Prop :=
  (bv_unsigned (getr R r)) mod 2 ^ 16 = ds_bi_buf s.

(* [comment removed for export] *)
Definition KREGS (R : bvmap 5 word) : Prop :=
  getr R 10 = zw S /\ getr R 11 = zw T /\ getr R 12 = zw mc /\ getr R 13 = zw (S + 2047)
  /\ getr R 16 = zw (S + 5936) /\ getr R 17 = zw 65535 /\ getr R 5 = zw 0 /\ getr R 6 = zw (S + 2748)
  /\ getr R 7 = zw 38 /\ getr R 28 = zw 16 /\ getr R 29 = zw 31 /\ getr R 30 = zw 4 /\ getr R 31 = zw 9
  /\ getr R 20 = zw 10 /\ getr R 21 = zw 18446744073709551551 /\ getr R 22 = zw 15 /\ getr R 2 = zw SP.

(* [comment removed for export] *)
Definition HREGS (R : bvmap 5 word) (n pl c k mx mn : Z) : Prop :=
  KREGS R /\ getr R 15 = zw c /\ getr R 14 = zw n /\ getr R 24 = zw k
  /\ getr R 26 = zw mx /\ getr R 27 = zw mn /\ getr R 1 = zw pl.

(* [comment removed for export] *)
Definition DREGS (R : bvmap 5 word) (n pl c nl k mx mn : Z) : Prop :=
  KREGS R /\ getr R 23 = zw c /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl
  /\ getr R 25 = zw (k + 1) /\ getr R 24 = zw k
  /\ getr R 26 = zw mx /\ getr R 27 = zw mn /\ getr R 1 = zw pl.

(* [comment removed for export] *)
Definition GREGS (R : bvmap 5 word) (n c nl : Z) : Prop :=
  KREGS R /\ getr R 23 = zw c /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl /\ getr R 25 = zw 0.

(* [comment removed for export] *)
Definition JREGS (R : bvmap 5 word) (n pl' nl k' mx' mn' : Z) : Prop :=
  KREGS R /\ getr R 23 = zw pl' /\ getr R 14 = zw (n + 1) /\ getr R 15 = zw nl /\ getr R 25 = zw k'
  /\ getr R 26 = zw mx' /\ getr R 27 = zw mn'.

Definition TGT (nl : Z) : word := if nl =? 0 then ((waddr! (AddrU.f_send_tree + 0x8e8)) : word) else ((waddr! (AddrU.f_send_tree + 0x224)) : word).
Definition SNEXT (n : Z) : word := if n + 1 =? mc + 1 then ((waddr! (AddrU.f_send_tree + 0x944)) : word) else ((waddr! (AddrU.f_send_tree + 0xc0)) : word).

(* [comment removed for export] *)
Definition CLOBI : list reg := [1; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ST_CLOB : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition stF (f : nat) (x : Z) : Z :=
  match f with 0%nat => pb (tree_dl ds t) x | 1%nat => pb (ds_bl_tree_fc ds) x | _ => pb (ds_bl_tree_dl ds) x end.

Definition stC : cfg := CFG [(0%nat, 65536); (1%nat, 65536); (2%nat, 65536)] [] [EVar 49%nat]
  [(addr! (AddrU.f_send_tree + 0xc0)); (addr! (AddrU.f_send_tree + 0x100)); (addr! (AddrU.f_send_tree + 0xb4)); (addr! (AddrU.f_send_tree + 0x944)); (addr! (AddrU.f_send_tree + 0x224)); (addr! (AddrU.f_send_tree + 0x8e8)); (addr! (AddrU.f_send_tree + 0x11c));
   (addr! (AddrU.f_send_tree + 0x698)); (addr! (AddrU.f_send_tree + 0x778)); (addr! (AddrU.f_send_tree + 0x854)); (addr! (AddrU.f_send_tree + 0x33c)); (addr! (AddrU.f_send_tree + 0x8c0)); (addr! (AddrU.f_send_tree + 0x5b8)); (addr! (AddrU.f_send_tree + 0x918))] [].

Definition KP : list (Z * expr) :=
  [(10, EVar 32); (11, EVar 36); (12, EVar 37); (13, EAdd (EVar 32) (ELit 2047));
   (16, EAdd (EVar 32) (ELit 5936)); (17, ELit 65535); (5, ELit 0); (6, EAdd (EVar 32) (ELit 2748));
   (7, ELit 38); (28, ELit 16); (29, ELit 31); (30, ELit 4); (31, ELit 9);
   (20, ELit 10); (21, ELit 18446744073709551551); (22, ELit 15); (2, EVar 45)].

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 17); (36%nat, 2 ^ 63); (37%nat, 600); (38%nat, 600);
   (39%nat, 16); (40%nat, 65536); (41%nat, 200); (42%nat, 65536); (43%nat, 200); (44%nat, 10); (45%nat, 2 ^ 63);
   (46%nat, 200); (47%nat, 65536); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64); (54%nat, 2 ^ 64);
   (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64); (58%nat, 2 ^ 64); (59%nat, 2 ^ 64); (60%nat, 2 ^ 64);
   (61%nat, 2 ^ 64)].
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [stF].

(* [comment removed for export] *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; st_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; nf; apply pb_range.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_with vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals stF F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_with_open vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals stF F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds pins pv := run_with VB fuel dirs rds pins pv.
Local Ltac run_open fuel dirs rds pins pv := run_with_open VB fuel dirs rds pins pv.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HP :=
  let P1 := fresh "Pbinv" in let P2 := fresh "Pfc" in let P3 := fresh "Pdl" in let P4 := fresh "Plen" in let P5 := fresh "Plens" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5);
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P1 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_dl s6u_segs _ _ _ t Har) as TDl; pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  (* [comment removed for export] *)
  rewrite ?tree_dl_set_bi_buf in TDl; rewrite ?tree_fc_set_bi_buf in BLc; rewrite ?tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc';
  let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hfr112 as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold dsl_SIZE in HfS, HfP;
  pose proof Htt2 as Htt2'; open_ubt HUB.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | f_equal; change (2 ^ 3) with 8; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : RBr _ _ _ |- _ => exact H end ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'u; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K20 & K21 & K22 & K2).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac hregs H := destruct H as (HK & P15 & P14 & P24 & P26 & P27 & P1).

Definition HP (plp : list (Z * expr)) : list (Z * expr) :=
  KP ++ [(15, EVar 39); (14, EVar 38); (24, EVar 41); (26, EVar 43); (27, EVar 44)] ++ plp.

(* [comment removed for export] *)
Lemma HT2 : (S + toff t) mod 2 = 0.
Proof. pose proof Htt2 as (_ & _ & E). apply mod2_of_mod8; [exact (ubt_S8 _ _ HUB) | exact E]. Qed.

(* [comment removed for export] *)
Lemma h_emit : forall regs m0 m s n pl c k mx mn,
  CI m0 m s -> HREGS regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  (mx <= k + 1 \/ c <> L (n + 1)) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom)
    /\ DREGS R n pl c (L (n + 1)) k mx mn
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m0 m s n pl c k mx mn (HB & HPu & HAG) HRg Hn Hc Hk Hmx Hmn Hcase.
  open_br HB HPu. hregs HRg. kd HK.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl ds t) (n + 1) = L (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  destruct (Z_le_gt_dec mx (k + 1)) as [C1|C1].
  - run_open 40%nat [false; false; false; true] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold DREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run_open 40%nat [false; false; false; false; false] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold DREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma h_cont : forall regs m0 m s n pl c k mx mn,
  CI m0 m s -> HREGS regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  k + 1 < mx -> c = L (n + 1) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m s6u_rom)
    /\ JREGS R n pl c (k + 1) mx mn
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m0 m s n pl c k mx mn (HB & HPu & HAG) HRg Hn Hc Hk Hmx Hmn C1 Ec.
  open_br HB HPu. hregs HRg. kd HK.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl ds t) (n + 1) = L (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  run_open 40%nat [false; false; false; false; true] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
      [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
  unfold JREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac gregs H := destruct H as (HK & P23 & P14 & P15 & P25).
Local Ltac jregs H := destruct H as (HK & P23 & P14 & P15 & P25 & P26 & P27).

Definition GP : list (Z * expr) := KP ++ [(23, EVar 39); (14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (25, ELit 0)].
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition cntsnz (c nl : Z) : Z * Z := if c =? nl then (6, 3) else (7, 4).

Lemma tnz_blk : forall regs m n c nl,
  GREGS regs n c nl -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 < nl < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x224)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m s6u_rom)
    /\ JREGS R n c nl 0 (fst (cntsnz c nl)) (snd (cntsnz c nl))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m n c nl HG Hn Hc Hnl. gregs HG. kd HK.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof Hmc as Hmc'.
  unfold cntsnz.
  destruct (Z.eqb_spec c nl) as [Ecn|Ecn]; cbn [fst snd].
  - subst c. run_open 30%nat NoDirs NoReads GP [S; 0; 0; 0; T; mc; n; nl; nl; 0; 0; 0; 0; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold JREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
    all: cnt_reg HR.
  - run_open 30%nat NoDirs NoReads GP [S; 0; 0; 0; T; mc; n; c; nl; 0; 0; 0; 0; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold JREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
    all: cnt_reg HR.
Qed.

Lemma tz_blk : forall regs m n c,
  GREGS regs n c 0 -> 0 <= n <= mc -> 0 <= c <= 15 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x8e8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m s6u_rom)
    /\ JREGS R n c 0 0 138 3
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m n c HG Hn Hc. gregs HG. kd HK.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof Hmc as Hmc'.
  run_open 30%nat NoDirs NoReads GP [S; 0; 0; 0; T; mc; n; c; 0; 0; 0; 0; 0; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold JREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma latch_blk : forall regs m n pl' nl k' mx' mn',
  JREGS regs n pl' nl k' mx' mn' -> 0 <= n <= mc -> 0 <= nl < 65536 -> 0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 ->
  (pl' = -1 \/ 0 <= pl' <= 15) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m s6u_rom) (mkst R (SNEXT n) m s6u_rom)
    /\ HREGS R (n + 1) pl' nl k' mx' mn'
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m n pl' nl k' mx' mn' HJ Hn Hnl Hk Hmx Hmn Hpl. jregs HJ. kd HK.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof Hmc as Hmc'. unfold SNEXT.
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - run_open 20%nat [true] NoReads (KP ++ [(14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (25, EVar 41); (26, EVar 43); (27, EVar 44)])
        [S; 0; 0; 0; T; mc; n; 0; nl; k'; 0; mx'; mn'; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold HREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run_open 20%nat [false] NoReads (KP ++ [(14, EAdd (EVar 38) (ELit 1)); (15, EVar 40); (25, EVar 41); (26, EVar 43); (27, EVar 44)])
        [S; 0; 0; 0; T; mc; n; 0; nl; k'; 0; mx'; mn'; SP; 0; 0]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold HREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FRAME (m : word -> option byte) (v : list Z) : Prop :=
  match v with
  | [v0; v1; v2; v3; v4; v5; v6; v7; v8; v9; v10; v11; v12] =>
      cell s6u_segs m (SP + 104) 8 v0 /\ cell s6u_segs m (SP + 96) 8 v1 /\ cell s6u_segs m (SP + 88) 8 v2
      /\ cell s6u_segs m (SP + 80) 8 v3 /\ cell s6u_segs m (SP + 72) 8 v4 /\ cell s6u_segs m (SP + 64) 8 v5
      /\ cell s6u_segs m (SP + 56) 8 v6 /\ cell s6u_segs m (SP + 48) 8 v7 /\ cell s6u_segs m (SP + 40) 8 v8
      /\ cell s6u_segs m (SP + 32) 8 v9 /\ cell s6u_segs m (SP + 24) 8 v10 /\ cell s6u_segs m (SP + 16) 8 v11
      /\ cell s6u_segs m (SP + 8) 8 v12
      /\ Forall (fun x => 0 <= x < 2 ^ 64) v
  | _ => False
  end.

Lemma exit_blk : forall regs m v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12,
  KREGS regs -> FRAME m [bv_unsigned ra; v1; v2; v3; v4; v5; v6; v7; v8; v9; v10; v11; v12] -> mapped m SP 112 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x944)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 8 = zw v1 /\ getr R 9 = zw v2 /\ getr R 18 = zw v3 /\ getr R 19 = zw v4
    /\ getr R 20 = zw v5 /\ getr R 21 = zw v6 /\ getr R 22 = zw v7 /\ getr R 23 = zw v8 /\ getr R 24 = zw v9
    /\ getr R 25 = zw v10 /\ getr R 26 = zw v11 /\ getr R 27 = zw v12
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 K (C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & U) MF. kd K.
  repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H as [? H] end.
  pose proof HLb as (HS' & HPB' & _); unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'. pose proof Hmc as Hmc'.
  pose proof Hret as Hret'. rewrite <- (zw_u ra) in Hret'. unfold ret_ok in Hret'. unfold mapped in MF.
  run_open 30%nat NoDirs [RVal (EVar 49); RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53); RVal (EVar 54);
                    RVal (EVar 55); RVal (EVar 56); RVal (EVar 57); RVal (EVar 58); RVal (EVar 59); RVal (EVar 60); RVal (EVar 61)] KP
      [S; PB; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0; 0; bv_unsigned ra; v1; v2; v3; v4; v5; v6; v7; v8; v9; v10; v11; v12]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ _ _) =>
      exists R; split; [exact Hms|]; clear Hms
  end.
  repeat split; try (let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; first [reflexivity | f_equal; lia | rewrite zw_u; reflexivity] end).
  fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition cnts0 : Z * Z := if L 0 =? 0 then (138, 3) else (7, 4).

Lemma pro_blk : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  PURE ds ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_send_tree) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m1 s6u_rom)
    /\ CI m1 m1 ds
    /\ HREGS R 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)
    /\ FRAME m1 [bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26); bv_unsigned (getr regs 27)]
    /\ mapped m1 SP 112
    /\ (forall r : reg, reg_in r (2 :: CLOBI)%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_SendTree6u_1 ()) [] "#>tsp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004mS1AQ!t8$5PS1B!s~$!tK$CO1S1Dg005nS1Eg006JS1FQ15Q1DO2dO3O2g006mS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gg0087S1Jp,1Sg008TS1Kp,1tO1O2S1LO1S1M!t-/2!t--!v&%1!v,+NO1S1OO1S1P!t;-P!t;,p,2mc!t~13!sv1!sp&Q!sf-Q!sf$S1R!si'sp!si14!si-3O1!sa-!s7%!sf&SO2p,2raO3g009lS1Tp,2dsO1p,4HBR0g00;IS1Ug00<PS1V!uY-!u_+!xx51!s/-!uv$WO1S1XO1S1YO1!s$'S1ZO1S1[!s8,!s<%\!t371Q!sO5]!t\:1Q1Z!sR1O1S1^p,1Fp,4mem0p,1Sp,1pp,3PBLp,3mem!uo%;f1Q!u{+g00=bS1_g00>=!sR'2dsO2S1`Q!s>$?US1aQ1?g00A5S1bg00BIS1c!sN$f0O2S1dQ1dO3i202t'pB1120S1eQ1_Q!s_$Q!sZ$CgS1f!sZ-gQ1gO3!sT'h!sT$?g00EES1ig00EcQ!s-$G;S1j!t|&O2!tq%O3S1kg00H`S1l!sB+S1mO2S1nO2S1og00J=S1pQ1>!s%$p!}?%JWS1qQ!~?&8!vU%rO1S1spB1000S1tQ1t!uo%K9S1uQ1Vg00LBS1vp,2fxf;!z5$<!y=@1!wn-!s+%!~;$w!t>%x!wv'y!x13O1S1zQ1EO3S1{!wz%g00MIS1|O5Q!tP'1!tP@!tJ%!t%8}!t%&~f0Q1|O5S20O3!ub%NZS21f0f0!vl%3S22!s?%P5S23f1g00QSS24g00R1S25!|p$g00RO!sW$p,1tQ24O3S26Q!sL$SiS27Q1i!x3%TFS28O3S29g00UdS2:!sA%Q!s<%;O7S2<!t?%VAS2=f0g00W_S2>!sf%X?S2?!uj$@!wG&!~V/O3S2@O2O2Q!sV$Q!sQ88O1S2A!sT&B!sTC1Q17O1S2CO1S2D!s\&E!s\C2Q!sW%FO1S2G!s\&H!t:E!s\%IO1S2J!s\&K!t:E!yk$2LO1S2M!s\&N!s\CwO1S2O!sT&P!t2FHO1S2QO1S2R!s\&S!vZF!s\$TO1S2U!s\&V!t:FOO1S2WO1S2X!s\&Y!t:F!s\$ZO1S2[!s\&\!s\CXO1S2]!sT&^!t2FW!|O$2_!sY&`O2O2g00XiS2aQ1iO1O3!s$<!|W&YIS2b!{>$ZSS2cp,2sp!}y7!#<F'2dO1S2eO1S2fO1S2g!s<%hO2S2iQ2hO3S2jQ16Q15O1S2k!#6=$[0S2lg00[PS2mf0Q2>Q2k!uC'Q!u6&ng00\]S2oO3S2p!uA$^;S2qO3S2r!#=;,f1O2S2sQ1@f=f1O2O3!#5|$i211rpB1121O2!s$'i222m1pB012!s4$31R!s3$3O2f0Q1`Q1oQ1_Q1eQ1nQ!#7?/!#6q%Q1uQ1V!#5='?Q!#5Z&Q1|O5Q!#4[%Q22!s+$<!s+$=!uY%!x%/?Q!~k9?Q!~U9?Q!~79?Q!}q9?Q!}S9?Q!}59?Q!|w9?Q!|Y9?Q!|;9?Q!{u9?Q!{W9?Q!{A9?Q!z~%Q!zyIQ2jQ2kQ!y-+!x}%A!x}/!xx3!xr'!xm/!xd%_Q1hQ1m!xmGC!xmZC!xm:C!xm:C!xm:C!xm:C!xm:C!xm:C!xm:C!xm:C!xm:C!xm:C!xm:C!xm:C!xmgE!xmS!xd%_Q1kQ!#C8'!xtGG!xtZG!xt:G!xt:G!xt:G!xt:G!xt:G!xt:G!xt:G!xt:G!xt:G!xt:G!xt:G!xt:G!xtgI!xtS!xk-f=Q1`!x^$_g00^[S2t!#Dg$_7S2u!#IJ+2vQ2tQ!s8+Q1BQ19O1S2wO2S2xO2S2y!sm%Q!sh'`YS2z!sh+g00b9S2{Q!s:+g00bUS2|Q1QQ!sm%}O2O2S2~!sl/c2S30!tV,31Q2tQ!s8+!#KN%2S32O2S33O2S34!{7GL!{7ZL!{7:L!{7:L!{7:L!{7:L!{7:L!{7:L!{7:L!{7:L!{7:L!{7:L!{7:L!{7:L!{7gN!{7R2yQ34!st$~Q33!xmGP!xmZP!xm:P!xm:P!xm:P!xm:P!xm:P!xm:P!xm:P!xm:P!xm:P!xm:P!xm:P!xm:P!xmgR!xmS~Q33p,3HLbg00dS!#Yu$!#Yn-O4!#4J-p,1SO2S35Q2tQ!#_b'e[S36O2S37Q!#4B$!#K:%!s%$2dO1S38O1S39O1S3:O1S3;O2S3<O2O2S3=!#5S1fiS3>p,1p!#4d$?!t9%Q!s:'!#4f+@Q3<O2S3AO2S3B!#7,$h<S3CQ2tQ37!sX+O2!s7$@!u3%O2S3D!sS&VS3Ep,1F!uA&!#R`&LO1S3FO1S3GO2S3HQ2A!{J%!sT71!#Y&42Q2TO1S3I!#W_'3J!s1,KO2S3LQ1Q!szA1Q!s[,O2S3M!sB$7O1S3NO3!s]'!v423!xX%S3OO2S3PO2S3Q!~3GU!~3ZU!~3:U!~3:U!~3:U!~3:U!~3:U!~3:U!~3:U!~3:U!~3:U!~3:U!~3:U!~3:U!~3gW!~3R3=Q3Q!yq$BQ3P!xmGY!xmZY!xm:Y!xm:Y!xm:Y!xm:Y!xm:Y!xm:Y!xm:Y!xm:Y!xm:Y!xm:Y!xm:Y!xm:Y!xmg[!xmS!xd%_Q3DQ3O!xmG]!xmZ]!xm:]!xm:]!xm:]!xm:]!xm:]!xm:]!xm:]!xm:]!xm:]!xm:]!xm:]!xm:]!xmg_!xmSDQ3Og00ie!xQ$\Q1]Q!#pfHfWO!#i8%k0!sb1!sI%!s]'2dsO8S3R!sR%lAQ1V!sI/2dsO4S3S!y~$!#S0+_g00mQ!sR/p!sR+T!sE%n`S3U!tx03memO3S3V!v=$b!t5,Q36O3S3W!s>/!#;S3S3X!#pB$omS3Y!vt$s!t%&f0O1g010FS3ZQ1rO1S3[O3O1Q!sN,3memf1O1Q!s@%!#an&41x!wL$4S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3b!xC%3RQ3b!}<Gb!}<Zb!}<:b!}<:b!}<:b!}<:b!}<:b!}<:b!}<:b!}<:b!}<:b!}<:b!}<:b!}<:b!}<gd!}<S!xd%_Q3SQ3a!xmGf!xmZf!xm:f!xm:f!xm:f!xm:f!xm:f!xm:f!xm:f!xm:f!xm:f!xm:f!xm:f!xm:f!xmgh!xmS!xd%!#5W-3`!xtGj!xtZj!xt:j!xt:j!xt:j!xt:j!xt:j!xt:j!xt:j!xt:j!xt:j!xt:j!xt:j!xt:j!xtgl!#adR!xk0_Q3TQ3_!xtGn!xtZn!xt:n!xt:n!xt:n!xt:n!xt:n!xt:n!xt:n!xt:n!xt:n!xt:n!xt:n!xt:n!xtgp!~jS!xd%_Q3VQ3^!xmGr!xmZr!xm:r!xm:r!xm:r!xm:r!xm:r!xm:r!xm:r!xm:r!xm:r!xm:r!xm:r!xm:r!xmgt!xmS!xd%_Q3WQ3]!xmGv!xmZv!xm:v!xm:v!xm:v!xm:v!xm:v!xm:v!xm:v!xm:v!xm:v!xm:v!xm:v!xm:v!xmgx!xmS!xd%_Q3XQ3\!xmGz!xmZz!xm:z!xm:z!xm:z!xm:z!xm:z!xm:z!xm:z!xm:z!xm:z!xm:z!xm:z!xm:z!xmg|!xmSXQ3\g010h!#T<St!#T<%125S3c!#S?'Q3Hg013=S3dQ!s%7g013\S3e!#h;$fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3l!#x]+O5S3m!zf$!t9-!#hc%2wO2Q3l!#jo+5S3n!sR33LQ3f!#zA+O5S3o!sJ4MQ3h!#{Q+O5S3pg014;S3q!sL-!t5&Q1!$@n%3dQ3e!#U,&g015DS3rQ1iQ!$G=,O7S3sO2S3tO2S3uO2S3v!#T/%mQ3v!}/Fp+01@!}2Y!sa%!}58!sA&B!sA=E!sA=H!sA=K!sA=N!sA=P!sA=S!sA=V!sA=Y!sA=\!sA=^!sA=!}Ydp+01B!}\S!y9%_Q3nQ3u!yBJD!yB]D!yB=D!yB=D!yB=D!yB=D!yB=D!yB=D!yB=D!yB=D!yB=D!yB=D!yB=D!yB=D!yBjF!yBS!y9%_Q3oQ3t!yBJH!yB]H!yB=H!yB=H!yB=H!yB=H!yB=H!yB=H!yB=H!yB=H!yB=H!yB=H!yB=H!yB=H!yBjJ!yBS!y9%_Q3pQ3s!yBJL!yB]L!yB=L!yB=L!yB=L!yB=L!yB=L!yB=L!yB=L!yB=L!yB=L!yB=L!yB=L!yB=L!yBj!$6HR!y9$g016\S3w!#pa4p,1tfVO6Q!#A`-1JQ1LQ1QO2S3xQ3NQ3fg017jS3y!$iA$Q!#A^%f!sj+O2S3zO2O7g019C!t65g01:QS3{fW!t:4!$,w$KQ3{!$,h$|!t@%Q3y!s9$!t:'!$dE$Q3{!ua$7Q!uD7Q3{fX!uC53|!uC$!s~9f!s~1g01<1S3}Q1QQ!$2n$~Q2{Q24!v-%40!$2o$!sB$!s?&3<O2!wV+000S41!sK&!sY%2g01<YS43g01=5S44!t&%f1O3pB0000i252Ha!w{$5S45Q42Q43!t6'!t'/!sF$6Q!tl%2wO2S47Q!ta+2w!ta+2}!ta38!s|&!tL%2w!tL,!tF'9!tF0!sh0!sF$:!{9$ag01=YS4;O1g01>ES4<Q!s3'eS4=Q1if1O2S4>g01?CS4?!{U$g01?aS4@g01@ES4A!s;'A0S4Bg01AOS4CQ4Cg01AoS4Dg01BOS4EQ1ig01C:S4F!s1&]S4G!x#$3O2S4Hg01D@S4I!s9$B!$5G,!s%%!$g9&4!$4c%S4KO2O3g01DcS4LQ!s}$!s+'HQ!sn02Q!s\,MO2S4NO3!sH'!xG$OO3O4g01EJS4P!yQ$EjQ!uR&Q4DO2S4Qg01FLf0f2g01G>S4RQ2lg01GXS4SO2S4TQ1?!s9%H8f0f2O2Q4SO3dg01Hd!w8$4f1O3O4S4Ui264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!$\$$9!u,$?!s+$Jf0Q4KO2!~G$!s3$MO2!uJ$O3!x\$9f0p,1SO1i2:7__arith!sz$:i2;8__sat113!s8$;i2<!s8'4!s8$<i2=!s8'5!s8$=i2>!s8'6!s8$>!tY+!~\$4KO2S4V!t^%!s8%!w7$W!w/&X!wx$ICS4Y!wo$XQ1i!~C/f0!~:&!$=x$2I!w{%Z!~B%g01IaS4[!#O;'S4\O7i2?1z!v9$?f1Q4Vf0!#3?14V!s{&4ZQ4\O7p,3HspQ1!$>Q$h!$v7$2S4]Q2t!$bS$3<O2S4^O2S4_p,3Htt!sT&!$<,-1X!$<b'4`Q!$xk,4a!sT'J!s=+g01KES4b!tX$!#6{%O2O2S4c!$=~0!$p#,2QO1!s$22S4d!tY-3O1!st-Q2t!s4+!$AY&!|T28O1S4e!sy/S4fO2S4g!t[%hO2p,3Hmc!v<'4!$z8$2S4iQ2{!xC$2mc!tK'O2!tM-S4jO2p,6Hfr112g01Kb!#Wn$!#8$&!$&^1!w1%2hO7S4kQ1_Q4!#i|$!$?_$!$f?&4l!tY$!$'I&!s=+!#W2$!$Bi&2i!uu$!sy$p!$Be&4n!sG'@!sG0!$C?,O2S4oO2S4!xo$qO2S4r!#BeIY!#Be\Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Be<Y!#Bei!$;DR4_Q4r!zl$lQ4q!yBJ]!yB]]!yB=]!yB=]!yB=]!yB=]!yB=]!yB=]!yB=]!yB=]!yB=]!yB=]!yB=]!yB=]!yBj!$;qR!y9&_Q4mQ4p!yBJa!yB]a!yB=a!yB=a!yB=a!yB=a!yB=a!yB=a!yB=a!yB=a!yB=a!yB=a!yB=a!yB=a!yBjc!yBS!y9%_Q4nQ4o!yBJe!yB]e!yB=e!yB=e!yB=e!yB=e!yB=e!yB=e!yB=e!yB=e!yB=e!yB=e!yB=e!yB=e!yBjg!yBSnQ4og01M:!s|$tQ4c!#H6%s!yX$g!#Hc$g01NWS4t!#E['!#HS%u!%3N$4vO2S4wO2g01O7!#sn,HUBO!%>D$iQ4t!#r@$AO2S4x!s_$g01PH!sU42{!$`M'g01QY!sG9!#BY,g01Rk!sL9g01T!sN/UL!sN<V`S4y!sQ-Wl!u?<Q!sO'!uD&z!uD$!#F/'Q!#E['!#D1J21!}5\21!}5<21!}5<21!}5<21!}5<21!}5<21!}5<21!}5<21!}5<21!}5<21!}5<21!}5<21!}5<21!}5i23!#D1~!#D1%25!yB]5!yB=5!yB=5!yB=5!yB=5!yB=5!yB=5!yB=5!yB=5!yB=5!yB=5!yB=5!yB=5!yBj7!#D1~!#D1%29!yB]9!yB=9!yB=9!yB=9!yB=9!yB=9!yB=9!yB=9!yB=9!yB=9!yB=9!yB=9!yB=9!yBj;!#D1~!#D1%2=!yB]=!yB==!yB==!yB==!yB==!yB==!yB==!yB==!yB==!yB==!yB==!yB==!yB==!yBj?!#D1Vf5Q4mg01Y@S4{!so'Q1SO2S4|O1!t>$!#lr$!u$$4|O2S4}O2Q2{Q4}!$|:,;O1S4~O2S50!uC$!st+@!%FV%2A!%[C+2A!%[>$51O2S52!t6552O2S53!t6%53Q!s{3A!s{'D!s{-!%_g$S54O2S55!s{65O2S56!s{&6!s{4B!s{'G!s{-G!s{&7O2S58!s{68O2S59!s{&9!s{4C!s{'J!s{-J!s{&:O2S5;!s{6;O2S5<!s{&<!s{4D!s{'M!s{-M!s{&=O2S5>!s{6>O2S5?!s{&?!s{4E!s{'O!s{-O!s{&@O2S5A!s{6AO2S5B!s{&B!s{4F!s{'R!s{-R!s{&CO2S5D!s{6DO2S5E!s{&E!s{4G!s{'U!s{-U!s{&FO2S5G!s{6GO2S5H!s{&H!s{4H!s{'X!s{-X!s{&IO2S5J!s{6JO2S5K!s{&K!s{4I!s{'[!s{-[!s{&LO2S5M!s{6MO2S5N!s{&N!s{4J!s{']!s{-]!s{&OO2S5P!s{6PO2S5Q!s{&Q!s{4K!s{'_!s{-_!s{&RO2S5S!s{6SO2S5T!s{&T!s{+YQ1=!%g6+!s3$?Q1=f0Q1GQ1J!#kI%2S5UO1S5VO3i2@1bpB012@g01ZLS5WQ1i!sl%!so'Q5UQ4R!s=%!#5;$Q1!xB$Xg01ZiS5Y!#N]15Z!t{&!#OE+!u4'!sE$[!sE'zO!#{g05\Q5Y!#Qk+5]Q35Q!sU,x!sU3^Q3~Q41Q45Q!#}$'!#5b$_!#}$+4~O!#}$&50!sh3`!#}$/4~!#}$35a!#}$/!sh0!sF$bQ47Q48Q49Q4:Q5Y!#T`15c!s`&!#sk+Q4!v,'4u!t^3!#yd$aQ4;O1Q!#}l%Q4>Q!#}X%Q4@!#zz+BQ4C!s%$DQ4EQ!#|&%!#|<%g01[ZS5eQ!#|A-!xi%fO3S5gQ!s-%hO4Q4PO7Q4QQ4U!#zr$!#zf$!#z]$!u|$!#zU+f0!y\$cf0!ss&!s{%!#zP-!z8$!#zF$!#z:$!#z-$!#yz$!#yn$i2A!#z$&!t5%Ai2B!s8'8!s8$Bi2C!s8'9!s8$Ci2D!s8&20!s8$Di2E!s8'!t@%EO8!|d&LQ2nO2p+02HO6!#=G%!s@'1RO2Q5VO3p,3Hdl!xE$ZQ5\Q5]Q!yi25_Q5`Q5aQ!xU3cQ5dp-0!s%%!wzAg01\=S5j!x#7g01\aS5k!sB:]ES5l!sB7f3O6S5mQ!s`9Q!s[:4O6!sX;!ynA!$&o'3O1O2S5ng01]iS5oQ4H!yW'!tB:5O6S5pO7O7O7Q3ZQ4CO1!tS^24O2S5qQ5oQ5q!tI&S5r!saA5qg01^PS5s!t~,S5tO7O8!{^Ai2F4__p!$'C$Fi2G4__p!#CQ$Gi2H4__p3!s4$H!xz01_f1Q1_f!#Dd$!#~,'f0O2f!%<4%!#7w,!uH$u!#4P$f!v}$v!#3j/9!s+$F!s+$G!s+$Hf0Q4gQ4dQ4a!#}['!$$z$O5!}1A!|}%S5w!|t%!|h%!|\%!|P&!ti-!$6[$3!#_S$S5x!#9e%x!%@+3!s%5;!$%531O1S5yO1S5zO2O2p,4Hlen!}3_!#6%A!}$9!z:X!z/%!yR-{Q5mO7S5|!{9C5rQ5{!z#E!yw%!yU+!wF%f0O2S5}!y&%~Q1_Q5u!s@&1O2S60!y=7f0Q4jp,2mc!$+;$O3S61!y&G!y#G26!#=`%6Q1BQ38O1S62O2S63O2g01_7!yC%f!&#p&ig01`R!yX&2S6!sh$3S65eQ65g01aj!#f`+!$@;&66!z,$f0!sA0!#L^+!#41$67O2S68!sQ$Q1tg01cFS69Q1U!$_2Gf1f0O;S6!%vg'tQ2!$;9$6;!}h$Jf2!#?j$6<!$3&&6=g01dl!$`:JHLbf6f5f3g01f<S6>Q3lf!vK$?f!{Z+YQ1LQ!uB%@!#>f&LO2S6A!s4&!sB%B!s4'8!#>n16C!|F6!#A>$!vJ-D!#AC+!$1s+!#AH$67!sx3E!#AH/!#4i&!#AM26F!sM&6B!#AE/6G!uK&!x:%HQ6A!#@}+66!t;3I!#<PM!s%/2>Q4;g01g9S6Jg01geS6K!z-%hNS6LQ1iQ3kO2S6MQ!s?$Q!s:&gO2S6N!s4'eO2S6OO3S6PO3g01i7S6QO2!#3\&O3Q!$AO+icS6R!sp$!s+4!$Ag$5O2S6Sf5g01jAS6T!~k$O4f5Q!s2/!sR%3O2S6UO4S6Vf1!sl0!y8$Wf5!s;0!|K$X!sp/S6YO4O4S6Z!#5FB!#5/@!#DO$!$Bj$!t4$[!#DG$6\!#5H/!#5=+j!#6<Xs!t3'9O2!#6D&6]!s}mHO2S6^!t$+_!t$C!#?h\4`O2S6`!v=$!tJ%NO2S6a!tJ+b!#AA:7O6S6cO7S6d!tmw5fQ5oQ6[!#BoA8O6S6e!xAE!#;n\!wN-f!tT;9O6S6gO7S6h!tWC!vL/{O8!s$/!#CDBI4__x!#C6$Ii2J4__x!#C6$Ji2K4__x4!s4$Ki2L4__x5!s4$L!#<{%B012G!#Cd6!#46-tQ2cf1!#L{$6if0!#6W&!~l%jQ6j!#<+%4`!s9%kf8O2S6l!#<C&hf5O2f:!#<T,!sG%mf<!s:+4`!s:%nf;!#SP&f7O2S6o!#6L-!s+D!#>b&I!s+$J!s+$K!s+$L!#E97!%_m'!#Cv3!$E3&!%\t+!#Ci'6pO2S6q!$Gm$6rQ4^Q4h!#U_'!st%!#Rh%p,2spfAf?fkfnp+01Dp+01Ep+02B!#FL%?!#@H^i2M!#P,&2!s8$Mi2N!s8'!$Lg$Ni2O!s8'!$Lg$Oi2P!s8'!#Gr$PQ4Yg01j_S6sQ3lQ6s!#>`%4g01k>S6tf0!#<V$uQ50O2i2Q1n!yN$Q!#=}%6@Q!#=?7!#;B-6DQ6EQ6FQ6GQ6HQ6I!#;TRQ6J!#;10iO2S6vQ6PO3Q!#:t8Q!#94a!$Sx1!#Af$wO3S6x!#490!~@C]!#4;Y6c!toA6[Q5og01k^S6y!tz$OQ10Q3:O1O3S6z!tn&!#5c[6fQ6eO7S6{!sg[bQ6g!tM-!uDA!vt%!u?+<O3S6|!u:'!#5kI!#5c$!#5[$!#5S$!#5KV1Jf0!x^$!#GZ$}!#5>$f7Q2tf3!~Z$!#5#-6O2f9!#4|-6O2S6~!#4|&1Jf!#nX$!#`-3!#4ug4hQ6rQ4]!#43@>fk!#4+3!#3l$!#4+Y!s+$M!s+$N!s+$O!s+$P!uh&3Q6tQ3lO1S70O2S71!us$eg01lAS72Q1rQ6?O2S73g01laS74!#J^&75O6Q4YQ!#4<'!$Rh&f4!vn%6u!$Re&!#44G!#4$4!#HbE!y&3!#47>!%,Y-!ug$6O1S77O1S78O1S79O2S7:!sZ'MQ6OO3!#4b%S7;!s{&!s/+!t+278O2S7<!sd-!tC+eO1O2S7=!st->!st'!s/>!t7:3lO2S7?!t7-!s/%v!sF'fO2S7@O3S7A!t@+!#6r+S7B!#yJ0!#7'+!#Jt?7O2S7Cf7!#Jc,7!sA&6O2S7DO4f2Q6XO4S7E!#Jj'6Uf7Q6SO4O4!#80f!#Ff$!&VH%2S7FQ6wO3S7GQ5oQ!#Fy'!#ID`e!u-$a!#KE$7HQ5oQ7F!#97lt!sHBg01n7S7I!vBbOO2S7JQ6[O3S7K!u;$!#MZ'!#8'@a!sS$J!#Ga&7L!umE!t|^!#=J&6pO2S7MO3S7N!t|T!#^O+7O!#Jox!#M~-2d!#PI+7PQ6gO7S7Q!vBw!v%&J!v%H!xT%!v%+!u~\5{!#MB::O6S7R!x}FQ!}8aqQ5s!#C;5!v`^F!v`IG!v`2!#OK0!#@f`i2R4__x6!s4$Ri2S4__x7!s4$S!#A&/!#:u>tQ1Jf!#z{%7Sf3!#ND%cf4!#O`$7Tf2!#O`'8O2S7U!s3&3O2S7V!#=9%1Jf9f6O2Q2cf7!s`&W!sr$f7f9O2O2!sO,5!}Q$Q2cf8!sP&X!sP%8f5!#B<,4`f:O2S7Yf=O2S7Z!sg,7!~:&[f<!#BE'<f9O2f7!sf'6mf@!sp/!si$\f@O2S7]!u7&<O2S7^!s},;!s}$!sz/!#D6$;!#?V$!#QEM!#CfZR!s+$S!#Cr-f0Q6r!#Pv-!%Cn,!#Cn-!#f{%Ap,1Sf>!#Q/$fqfr!#Q3&2:!#D,,p,4HPBLO!#CV$:i2T9__sat594!#jo$Ti2U!s9+!#Pp$Ui2V!s9+!#Pq$Vi2W!s9+!#Pr$Wi2X!s9+!#Ps$Xi2Y!s9+!{E%Yi2Z!s9+!{R%Zi2[!s9+!#{o$[i2\!s9+!#{p$\i2]!s9'5!#{q$]i2^!s9+!u4%^i2_!s9+!u4%_i2`!s9+!u4%`!xh&6q!{\'71!#E4$S7_O2e!#ES+3O2Q!s9%73Q!#Ez:@!#Ez+!$q@/!#F#~!#F#E!#ET'7?!#ET0`!#DC&`!sY4<!#D85!#EB$!#D&'!saC7?Q!#Et/a!sY'!s/-!#DeA!#Cz-!#DO$f3!#D#s1!#D#'b!#D#%c!#D#l!#Cq%b!#Cqk!#;'E!#BE,d!#BC~Q7FO3S7e!#B80!#AcF!tD]7JQ!#CV$f!tD2L!#?$f!#>KWf!#=v/!sSBe!#BZ/!#hv~!xt-gQ!#B?~!#B?/!#LC4!vrXe!|D1!sSAc!#B?}!#B7$!#B/S6<!#9G'T!#92$UQ7U!#?N+4f5O2Q!#AU+4!#AU0:!#AU$!#AK+:O2O2S7hQ!#A:-<!#A:%if7!#@>'7f8!#@N$!#]8-=O2S7jf@O2Q!#A0';!t>/;!#A?$kf=!so+=!#A/~!#A/Z!#]r6!#A+$!#<^'!#A/R!s+$T!s+$!y3%V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!#>H+!#?6'!#>H/!#>}9Ep,1Ff4Q!#k3%!#q|$Qg01n[!%2Q+f3Q70fT!#?,p!zq'!$3/1!#<b%Wf1!#}',7l!#||`g!#ML/S7m!#3&+m!}VI!|o,5if!$G^%6!$#<$7n!z$5f0fA!y<%?O!#Cw$!#ctu2if3O2e!w]~!w],!wHb!#k%$!#7I4!s[F!#<l$!#]]$7FQ5fO3!s'$!#6s&!x,O6}!|$$S!$GS%2Q2hO!s'%!$7Y5I!$G\%fAf>!x3}71Q5UO2eO8!}W'ODi2a3Hb!#I3$ai2b3Hb!$@y$bi2c1v!s1$c!s+$@i2d2HM!s2$di2e2s!$2g$ei2f1!s=%fQ1tQ69Q!$6R'6;Q6=!$77Jg0200S7of6Q1Gf3O1Q6?O3f5O;!#6c3c!s+$@!s8-e!s+$fQ1>Q1t!$e=4!&W#8?Q1tf1Q7o!s%G!se'!$SK&!#|?%YO1O1S7pO2S7qO1S7rQ6>Q3l!$bE/V!$f%%S7sO2O3!sk42Q2WO1S7t!ss%uO2S7vO1S7w!ss9B!ss%x!ss;!%Dh%S7yO2S7zO1S7{!sp9E!sp%|!sp73F!sk%}O2S7~O1S80!sk9H!sk$81!t];F!t]&8!sM$3O1S84!sp9K!sp%5!sp14~O2S86O1S87!s^9N!s^%8!tP42gO1S89O2S8:O1S8;!sf9P!sf%<!sf47tO1S8=O2S8>O1S8?!sf9!%EH$8@!sf13GO2S8AO1S8B!s^9V!s^%C!vX5!t|$DO2S8EO1S8F!sf9Y!sf%G!sf12XO2S8HO1S8I!s^9\!s^%J!s^2wO2S8KO1S8L!s^9^!s^%M!s^2AO2S8NO1S8O!s^9`!s^%PO2!#R_$YQ1t!}-Q!|f8W!|f&!t]$!|;8W!|;&!sH%{!sH9E!sH+!{H8W!{H&!sH%4!sH9K!sH,7!sH9N!sH,;!sH9P!sH,?!sH9S!sH,B!sH9V!sH,F!sH9Y!sH,I!sH9\!sH,L!sH9^!sH,O!sH9`!sH'S8Q!#797X!#791!&-^&4Q!'Au'O3Q23f5Q24Q!'AG%Q26!s4$9Q2;O7!$qB/1@f8f1O2!tQ&\!$qH4S8R!$w<I!%I#\2!%I#<2!%I#<2!%I#<2!%I#<2!%I#<2!%I#<2!%I#<2!%I#<2!%I#<2!%I#<2!%I#<2!%I#<2!%I#i2_f1O2S8S!$w?Bi2g2R'!s4$g!#Oo0i2h3Hms!s_$h!#@r&!yD3W!{0:3Q1~Q8Q!{1-4!{1L7!u1%T!u@&!%Q]5g0218S8U!{6G\!{6]\!{6=\!{6=\!{6=\!{6=\!{6=\!{6=\!{6=\!{6=\!{6=\!{6=\!{6=\!{6=\!{6j^!%#LKgf6Q8U!y$>[!y$1S8!sD+f7!#7#/!y<,3f7!z}=!yW=[!#Fz&8W!sD9!#FK$8X!sD9!#Ew$8Y!sD9!#EP%Z!sD9!#D|%[!sD9!#Db%\!sD9!#D@%]!sD9!#Cv%^!sD9!#C\%_!sD9!#C:%`!sD9!#Bx%a!sD9!#B^%b!sD9!#BD%c!y~GS8d!z%61@f9!#4$$e!s}&]!s5%f!z5A!#CReZ!y>+gO2S8hO3S8i!#C[8Z!yK+jO2S8kO3S8l!#Cd8Z!yX+mO2S8nO3S8o!#Cm8Z!ye+pO2S8qO3S8r!#Cv8Z!yr+sO2S8tO3S8u!#D#8Z!z#+vO2S8wO3S8x!#D08Z!z4+yO2S8zO3S8{!#D98Z!zA+|O2S8}O3S8~!#DB8Z!zN'90O2S91O3S92!#DK8Z!z['93O2S94O3S95!#DT8Z!zh'96O2S97O3S98!#D]8Z!zu'99O2S9:O3S9;!#Df8Z!{&'9<O2S9=O3S9>g021RS9?!#4s4Z!#4s19@!#4s'6Q1~Q9>!#4t-1Q9>Q9>!%sD$3S9A!#5+%6!#5+;S9B!#5/$Q9>!}$&8g!s/'j!s/'m!s/'p!s/'s!s/'v!s/'y!s/'|!s/&9!#6%&93!s/'6!s/'9!s/'<!~#,S9CO3S9DO3S9EO3S9FO3S9GO3S9HO3S9IO3S9JO3S9KO3S9LO3S9MO3S9NO3S9OO2S9P!uB$b!uB$!%pU%9QQ8RO2S9!s'$SO2S9TO2f2Q9?Q9AQ9TQ9?!#Z]J!vy+;Q1_!'iv+Q3Ug021mS9U!wF%O3S9VO2f7Q9;!&KP$7Q98!s0+5!s0+2!s0'8~!s0+{!s0+x!s0+u!s0+r!s0+o!s0+l!s0+i!s0&!yH%!s3$p+02SQ7qQ8g!#cat!%'IZ!#gi$!#bj%g!$=;%7pO2S9WO3S9X!#s7'!%'6B2tQ5iQ1JQ5!sg'YO2!#bU$!%',I!s+$!#bKT!vj~!vjQ!vd%9X!$%&$9Z!#zd1!v_F1JQ9Y!#X0$9[f0!v^~!v^,O7Q7vQ8j!zR~!zRhuO2S9\O3S9]!zRY!sg$^!zR~!zR~!zRc]!zR&_!zRY^!zR&`!zR~!zR3zQ8m!zR~!zRhyO2S9aO3S9b!zRY!sg$c!zR~!zR~!zRc!$8&%9d!zRYc!zR&e!zR~!zR3~Q8p!zR~!zRh}O2S9fO3S9g!zRY!sg$h!zR~!zR~!zRcg!zR&i!zRYh!zR&j!zR~!zR283Q8s!zR~!zRg82O2S9kO3S9l!zRX!sg%m!zR~!zR~!zRcl!zR&n!zRYm!zR&o!zR~!zR36Q8v!zR~!zRg4~O2S9pO3S9q!zRX!sg%r!zR~!zR~!zRcq!zR&s!zRYr!zR&t!zR~!zR3:Q8y!#5~~!#5~f9O2S9uO3S9v!#5~X!sg$w!zR~!zR~!zRcv!zR&x!zRYw!zR&y!zR~!zR3>Q8|!zR~!zRh=O2S9zO3S9{!zRY!sg$|!zR~!zR~!zRc{!zR&}!zRY|!zR&~!zR~!zR3AQ90!zR~!zRg3GO2S:0O3S:1!zRX!sg%2!zR~!zR~!zRb:1!zR%:3!zRX:!%Vf%:4!zR~!zR3EQ93!#5~~!#5~fDO2S:5O3S:6!#5~X!sg$7!zR~!zR~!zRc6!zR&8!zRY7!zR&9!zR~!zR3HQ96!zR~!zRg2XO2S::O3S:;!zRX!sg%<!zR~!zR~!zRc;!zR&=!zRY!%$6$S:>!zR~!zR3KQ99!zR~!zRhwO2S:?O3S:@!zRY!sg$A!zR~!zR~!zRc@!zR&B!zRYA!zR&C!zR~!zR3NQ9<!zR~!zRa!vl%D!zGY!vi$E!zG~!zG~!zGcD!vY&F!zGYE!v\&G!zG~!zG29?!$2F,9Vp+02Tg023HQ9UQ9>O2O4O4Q9?Q9BQ9Sf1!s1$PQ9RQ9?!'Tg$Q9>Q7qQ3lQ8gO5Q!'T~&!s=$v!s=$jO5S:H!s@1z!s@$mO5S:I!s@1~!s@$pO5S:J!s@083!s@$sO5S:K!s@16!s@$vO5S:L!s@1:!s@$yO5S:M!s@1>!s@$|O5S:N!s@1AQ3lQ90O5S:O!s@1E!s@$3O5S:P!s@1H!s@$6O5S:Q!s@1K!s@$9O5S:R!s@1N!s@$<O5S:Sg024ZQ!$}1%_Q5}Q2{f0Q50O2S:TO!$C&$4S:UQ9OO3S:VO2S:WO2S:XO2S:YO2S:ZO2S:[O2S:\O2S:]O2S:^O2S:_O2S:`O2S:aO2g025;S:b!tT$;!x%+Q8NQ9=Q!s>&8!s>-KQ9:!s>'5!s>-HQ97!s>'2!s>-EQ94!s>&8~!s>-AQ91!s>'{!s>->Q8}!s>'x!s>-:Q8z!s>'u!s>-6Q8w!s>'r!s>-3Q8t!s>'o!s>,7~Q8q!s>'l!s>-zQ8n!s>'i!s>-vQ8kg026OS:c!$Fl&q!sF,!#3z~!#3zO9XQ4LQ!$9BM!&&h$9YQ9Y!&=AQ!s+$!#7E~!#7EE!&2I~!&2I4!%5C0S:d!&2I$:e!$z'H!%4I$!wb+S:f!&2ZVhf!~]$gf1O2S:hQ!&+'%JQ6!$>K%:iO2S:j!$z'3Ff0Q4^!xI$p,3HspO3S:k!t=$!xRrS:l!xUB!xC/!xa5!xU~!xU%5m!#=PAHQ5oQ!%m['S:!xU$n!xUI!$?t$!%l+,!xRPf1Q2tf0!%vc$:oO2S:p!#>I&!#B#$!&K/2!xL-]!xL2q!t7$!xLtr!t_&7qQ7!zK$s!%iX$S:tO8Q:lQ:t!~E~!~EO!}QR!$@}&S:u!w}P!}=3uO2S:vO2S:w!wo5Q!}'{x!%6V/!wi&v!%6V&2S:y!yQ&!%z^w!wgZ!|cK_!|c]!|O,v!|O?Q!|={z!wR,!|=%{!|='|Q!%rm$8kO2S:}Q74Q3lQ8jO2S:~!%Sm7:sQ7vO2S;0!s4$yQ7qO!%Sky!x?B!%FYV!#5q$!$Jt,!xaE!#;u'!#@[F!vB%9[Q9^O2!s1$`Q9YO!#n|~!#n|,3CQ!w]&{!w]&eQ:}Q:~O6O=!#5m~!#5m~5oQ!$H@'S;1!#5m_yO2S;2O2S;3!#5m~!#5m0;4!#5m6z!#5m+;5!#5m~!#5m~iQ!$IH$!#5ma;2!#5m~!#5m:;6!wR,70O2S;7!#5m%;8!#5m&nO2S;9!#5m&mO2S;:O6S;;!#5p9zO2S;<Q2tQ;5!#5p~!#5p{!%UKH!xd%!#5pYc!#5p%e!#5p~!#5p5!w]%7!#5p';9Q;:!#5p~!#5p~!#5p&!$O^&S;=!#5p_}O2S;>O2S;?!#5p~!#5p1@!#5p6~!#5p,A!#5p~!#5p~iQ!$Pf$!#5pb>!#5p~!#5p;B!wR,!#5p$C!#5p&D!#5p&qO2S;E!#5p&pO2S;FO6S;G!#5p9~O2S;H!}9$A!#5p~!#5p{g!#5pHi!#5p]h!#5p%j!#5p~!#5p5!w]%C!#5p+EQ;F!#5p~!#5p~!#5p&!$V|&S;I!#5p^82O2S;JO2S;K!#5p~!#5p1L!#5p583!#5p,M!#5p~!#5p~iQ!$X+$!#5pbJ!#5p~!#5p;N!wR,!#5p$O!#5p&P!#5p&tO2S;Q!#5p&sO2S;RO6S;S!#5p883O2S;T!}9$M!#5p~!#5p{l!#5pHn!#5p]m!#5p%o!#5p~!#5p5!w]%O!#5p+QQ;R!#5p~!#5p~!#5p&!'$&';U!#5p^4~O2S;VO2S;W!#5p~!#5p1X!#5p66!#5p,Y!#5p~!#5p~iQ!$_J$!#5pbV!#5p~!#5p;Z!wR,!#5p$[!#5p&\!#5p&wO2S;]!#5p&vO2S;^O6S;_!#5p96O2S;`!}9$Y!#5p~!#5p{q!#5pHs!#5p]r!#5p%t!#5p~!#5p5!w]%[!#5p+]Q;^!#5p~!#5p~!#5p&!$e`&S;a!#Db_9O2S;bO2S;c!#5p~!#5p1d!#5p6:!#5p,e!#5p~!#5p~iQ!$fh$!#5pbb!#5p~!#5p;f!wR,!#5p$g!#5p&h!#5p&zO2S;i!#5p&yO2S;jO6S;k!#5p9:O2S;l!}9$e!#5p~!#5p{v!#5pHx!#5p]w!#5p%y!#5p~!#5p5!w]%g!#5p+iQ;j!#5p~!#5p~!#5p&!$l~&S;m!#5p_=O2S;nO2S;o!#5p~!#5p1p!#5p6>!#5p,q!#5p~!#5p~iQ!$n-$!#5pbn!#5p~!#5p;r!wR,!#5p$!$1>&;t!#5p&}O2S;u!#5p&|O2S;vO6S;w!#5p9>O2S;x!}9$q!#5p~!#5p{{!#5pH}!#5p]|!#5p%~!#5p~!#5p5!w]%s!#5p+uQ;v!#5p~!#5p~!#5p%!$tD'S;y!#5p^3GO2S;zO2S;{!#5p~!#5p1|!#5p6A!#5p,}!#5p~!#5p~iQ!$uL$!#5pbz!#5p~!#5p;~!wR,70O2S<!$S<$eS<1!#5p%91O2S<2!#5p%9!sK$3O6S<4!#5p9AO2S<5!}9$}!#5p~!#5pz!$~>,!xdE!#5pX:2!#5p$:4!#5p~!#5p4!w]%<0!#5p'<2Q<3!#5p~!#5p~!#5p&!${b&S<6!#Db_DO2S<7O2S<8!#5p~!#5p0<9!#5p6E!#5p+<:!#5p~!#5p~iQ!$|j$!#5pa<7!#5p~!#5p:<;!wR,!#5p$<!#5p&=!#5p&4O2S<>!#5p&3O2S<?O6S<@!#5p9EO2S<A!}9$:!#5p~!#5p{6!#5pH8!#5p]!&c'%:9!#5p~!#5p5!w]%<!#5p+>Q<?!#5p~!#5p~!#5p&!%'$&S<B!#5p^2XO2S<CO2S<D!#5p~!#5p1E!#5p6H!#5p,F!#5p~!#5p~iQ!%+0$!#5pbC!#5p~!#5p;G!wR,!#5p$H!#5p&I!#5p&7O2S<J!#5p&6O2S<KO6S<L!#5p9HO2S<M!}9$F!#5p~!#5p{;!#5pH=!#5p]!'35%:>!#5p~!#5p5!w]%H!#5p+JQ<K!#5p~!#5p~!#5p&!%2F&S<N!#5p_wO2S<OO2S<P!#5p~!#5p1Q!#5p6K!#5p,R!#5p~!#5p~iQ!%3N$!#5pbO!#5p~!#5p;S!wR,!#5p$T!#5p&U!#5p&:O2S<V!#5p&9O2S<WO6S<X!#5p9KO2S<Y!}9$R!#5p~!#5p{@!#5pHB!#5p]A!#5p%C!#5p~!#5p5!w]%T!#5p+VQ<W!#5p~!#5p~!#5p&!%9o&S<Z!#5p_AO2S<[O2S<\!#5p~!#5p1]!#5p6N!#5p,^!#5p~!#5p~iQ!%:w$!#5pb[!#5p~!#5p;_!wR,!#5p$`!#5p&a!#5p&=O2S<b!#5p&<O2S<cO6S<d!#5p9NO2S<e!}9$^!#5p~!#5p{D!#5pHF!#5p]E!#5p%G!#5p~!#5p5!w]%`!#5p+bQ<cO6O=Q9?Q:HQ:aQ!%;J+!%@6%!%;J3!s>+!%;J1!s>+!%;J1!s>+!%;J1!s>+!%;J1!s>+!%;J1!s>+!%;J1!s>+!%;J1!s>+!%;J1!s>'!%;J2!s>+!%;J$cQ8iQ7v!s>,!z}~!z}4!zfA]Q4LQ!&ErM!%;&%^Q9^!%;&~!%;&+:xQ:|O8!s-%Q;4Q!$oX8{!$oX$<fQ!$oX%v!#34~!#34r!$}u$!$oXO]!#34T`!$oX/^!#34~!#342!w]%7!w]&!$oX/!xF%@Q!$f-8{!$f-$<gQ!$f-%!xF~!xF{!$f-O!xFY!$f-,!xF~!xF5!w]%C!xF,!$f-+!xF%LQ!$\\8{!$\\$<hQ!$\\%!xF~!xF{!$\\O!xFY!$\\,!xF~!xF5!w]%O!xF,!$\\+!xF%XQ!$S28{!$S2$<iQ!$S2%!xF~!xF{!$S2O!xFY!$S2,!xF~!xF5!w]%[!xF,!$S2+!xF%dQ!$I`8{!$I`$<jQ!$I`%!xF~!xF{!$I`O!xFY!$I`,!xF~!xF5!w]%g!xF,!$I`+!xF%pQ!$@68{!$@6$<kQ!$@6%!xF~!xF{!$@6O!xFY!$@6,!xF~!xF5!w]%s!xF,!$@6+!xF%|Q!$6d8{!$6d%!$Oi$}!xF~!xF|!$6dP!xFX!$6d-!xF~!xF5!w]$<0!xF+!$6d,!xF$<9Q!$,:8{!$,:%mQ!$,:%!xF~!xF{!$,:O!xFY!$,:,!xF~!xF5!w]%<!xF,!$,:+!xF%EQ!#{h8{!#{h%nQ!#{h%!xF~!xF{!#{hO!xFY!#{h,!xF~!xF5!w]%H!xF,!#{h+!xF%QQ!#r>8{!#r>%oQ!#r>%!xF~!xF{!#r>O!xFY!#r>,!xF~!xF5!w]%T!xF,!#r>+!xF%]Q!#hl8{!#hl%pQ!#hl%!xF~!xF{!#hlO!xFY!#hl,!xF~!xF5!w]%`!xF,!#hl/IQ:`!#hl,!&%b%!#hl3!s>+!#hl1!s>+!#hl1!s>+!#hl1!s>+!#hl1!s>+!#hl1!s>+!#hl1!s>+!#hl1!s>+!#hl1!s>'!#hl%cQ8lQ7z!s>,!#hT~!#hTPbQ4LQ!'#tM!#hT%cQ9c!#hT~!#hT+;4Q;8O8!s-%!#c4;;7!#c4%qQ!#c4%z!~t~!~tt!#h#$!#c4Ob!~tUe!#c4/c!~t~!~t4!w]%C!w]&!#c4-!xF&!#c49;7!#c4%rQ!#c4%!xF~!xF{!#c4O!xFY!#c4,!xF~!xF5!w]%O!xF,!#c4'!xF&!#c49;7!#c4%sQ!#c4%!xF~!xF{!#c4O!xFY!#c4,!xF~!xF5!w]%[!xF,!#c4'!xF&!#c49;7!#c4%tQ!#c4%!xF~!xF{!#c4O!xFY!#c4,!xF~!xF5!w]%g!xF,!#c4'!xF&!#c49;7!#c4%uQ!#c4%!xF~!xF{!#c4O!xFY!#c4,!xF~!xF5!w]%s!xF,!#c4'!xF&!#c49;7!#c4%v!s4$}!xF~!xF|!#c4P!xFX!#c4-!xF~!xF5!w]$<0!xF+!#c4+!xF%!#c4:;7!#c4%wQ!#c4%!xF~!xF{!#c4O!xFY!#c4,!xF~!xF5!w]%<!xF,!#c4'!xF&!#c49;7!#c4%xQ!#c4%!xF~!xF{!#c4O!xFY!#c4,!xF~!xF5!w]%H!xF,!#c4'!xF&!#c49;7!#c4%yQ!#c4%!xF~!xF{!#c4O!xFY!#c4,!xF~!xF5!w]%T!xF,!#c4'!xF&!#c49;7!#c4%zQ!#c4%!xF~!xF{!#c4O!xFY!#c4,!xF~!xF5!w]%`!xF,!#c4/JQ:_!#c4,!&eV%!#c43!s>+!#c41!s>+!#c41!s>+!#c41!s>+!#c41!s>+!#c41!s>+!#c41!s>+!#c41!s>+!#c4$cQ8oQ7!tF-!#bt~!#btPgQ4LQ!'\>M!#bt%hQ9h!#bt~!#bt,@Q;DO!#bn$D!#]T<C!#]T%{!s4$MQ7~!~\~!~\t!#bG$!#]TOg!~\Uj!#]T/h!~\~!~\4!w]%O!w]&!#]T/!xF%!#]T:C!#]T%|!s4$Y!xF~!xF}!#]TO!xFY!#]T,!xF~!xF5!w]%[!xF,!#]T+!xF%!#]T:C!#]T%}!s4$e!xF~!xF}!#]TO!xFY!#]T,!xF~!xF5!w]%g!xF,!#]T+!xF%!#]T:C!#]T%~!s4$q!xF~!xF}!#]TO!xFY!#]T,!xF~!xF5!w]%s!xF,!#]T+!xF%!#]T:C!#]T$=0!s4$}!xF~!xF|!#]TP!xFX!#]T-!xF~!xF4!w]%<0!xF+!#]T,!xF$!#]T;C!#]T$=1Q!#]T%!xF~!xF{!#]TO!xFY!#]T,!xF~!xF5!w]%<!xF,!#]T+!xF%!#]T:C!#]T$=!u,$<F!xF~!xF}!#]TO!xFY!#]T,!xF~!xF5!w]%H!xF,!#]T+!xF%!#]T:C!#]T$=3Q!#]T%!xF~!xF{!#]TO!xFY!#]T,!xF~!xF5!w]%T!xF,!#]T+!xF%!#]T:C!#]T$=4Q!#]T%!xF~!xF{!#]TO!xFY!#]T,!xF~!xF5!w]%`!xF,!#]T/KQ:^!#]T+!'Cj&!#]T2!s>,!#]T0!s>,!#]T0!s>,!#]T0!s>,!#]T0!s>,!#]T0!s>,!#]T0!s>,!#]T$cQ8rQ83!s>,!#]<~!#]<PlQ4LQ!+3$M!#]<%mQ9m!#]<~!#]<,LQ;PO!$;d$P!#Wt<O!#Wt$=!%r6$YQ83!~D~!~Dtn!#WtTl!~DUo!#Wt/m!~D~!~D4!w]%[!w]&!#Wt/!xF%!#Wt:O!#Wt$=6!s4$e!xF~!xF}!#WtO!xFY!#Wt,!xF~!xF5!w]%g!xF,!#Wt+!xF%!#Wt:O!#Wt$=7!s4$q!xF~!xF}!#WtO!xFY!#Wt,!xF~!xF5!w]%s!xF,!#Wt+!xF%!#Wt:O!#Wt%8!s4$}!xF~!xF|!#WtP!xFX!#Wt-!xF~!xF5!w]$<0!xF+!#Wt,!xF$!#Wt;O!#Wt%9!sg$:!xF~!xF}!#WtO!xFY!#Wt,!xF~!xF5!w]%<!xF,!#Wt+!xF%!#Wt:O!#Wt%:!sg$F!xF~!xF}!#WtO!xFY!#Wt,!xF~!xF5!w]%H!xF,!#Wt+!xF%!#Wt:O!#Wt%;!sg$R!xF~!xF}!#WtO!xFY!#Wt,!xF~!xF5!w]%T!xF,!#Wt+!xF%!#Wt:O!#Wt%<!sg$^!xF~!xF}!#WtO!xFY!#Wt,!xF~!xF5!w]%`!xF,!#Wt/LQ:]!#Wt,!'tF%!#Wt3!s>+!#Wt1!s>+!#Wt1!s>+!#Wt1!s>+!#Wt1!s>+!#Wt1!s>+!#Wt$cQ8uQ86!s>,!#W\~!#W\PqQ4LQ!+\2M!#W\%rQ9r!#W\~!#W\,XQ;\O!$fz$\!#R<<[!#R<%=Q!#R<%6!~+~!~+ts!#R<Tq!~+Ut!#R</r!~+~!~+4!w]%g!w]&!#R</!xF%!#R<:[!#R<%>Q!#R<%!xF~!xF{!#R<O!xFY!#R<,!xF~!xF5!w]%s!xF,!#R<+!xF%!#R<:[!#R<%?Q!#R<%!xF~!xFz!#R<P!xFX!#R<-!xF~!xF5!w]$<0!xF+!#R<,!xF$!#R<;[!#R<%@Q!#R<%!xF~!xF{!#R<O!xFY!#R<,!xF~!xF5!w]%<!xF,!#R<+!xF%!#R<:[!#R<%!&Lk$F!xF~!xF}!#R<O!xFY!#R<,!xF~!xF5!w]%H!xF,!#R<+!xF%!#R<:[!#R<%BQ!#R<%!xF~!xF{!#R<O!xFY!#R<,!xF~!xF5!w]%T!xF,!#R<+!xF%!#R<:[!#R<%!s4$<^!xF~!xF}!#R<O!xFY!#R<,!xF~!xF5!w]%`!xF,!#R</MQ:\!#R<,!+GB%!#R<3!s>+!#R<1!s>+!#R<1!s>+!#R<1!s>+!#R<1!s>+!#R<$cQ8xQ8:!s>,!#Q|~!#Q|PvQ4LQ!,#\M!#Q|%wQ9w!#Q|~!#Q|,dQ;hO!%4X$h!#L\<g!#L\%DQ!#L\%:!}l~!}ltx!#L\Tv!}lUy!#L\/w!}l~!}l4!w]%!'@;$!#L\1!xF%!#L\:g!#L\%EQ!#L\%!xF~!xFz!#L\P!xFX!#L\-!xF~!xF5!w]$<0!xF+!#L\,!xF$!#L\;g!#L\%FQ!#L\%!xF~!xF{!#L\O!xFY!#L\,!xF~!xF5!w]%<!xF,!#L\+!xF%!#L\:g!#L\%GQ!#L\%!xF~!xF{!#L\O!xFY!#L\,!xF~!xF5!w]%H!xF,!#L\+!xF%!#L\:g!#L\%HQ!#L\%!xF~!xF{!#L\O!xFY!#L\,!xF~!xF5!w]%T!xF,!#L\+!xF%!#L\:g!#L\%IQ!#L\%!xF~!xF{!#L\O!xFY!#L\,!xF~!xF5!w]%`!xF,!#L\/NQ:[!#L\,!+l^%!#L\3!s>+!#L\1!s>+!#L\1!s>+!#L\1!s>+!#L\$cQ8{Q8!+m~+!#LD~!#LDQ{Q4LQ!,ENM!#LD%|Q9|!#LD~!#LD,pQ;tO!%TV$t!#F|<!'C0%=JQ!#F|%>!}T~!}Tt}!#F|T{!}TU~!#F|/|!}T~!}T4!w]$<0!w]&!#F|/!xF$!#F|;!'9^%=KQ!#F|%!xF~!xF{!#F|O!xFY!#F|,!xF~!xF5!w]%<!xF,!#F|+!xF%!#F|:!'04%=LQ!#F|%!xF~!xF{!#F|O!xFY!#F|,!xF~!xF5!w]%H!xF,!#F|+!xF%!#F|:!&~b%=!'0u$R!xF~!xF}!#F|O!xFY!#F|,!xF~!xF5!w]%T!xF,!#F|+!xF%!#F|:!&u8%=NQ!#F|%!xF~!xF{!#F|O!xFY!#F|,!xF~!xF5!w]%`!xF,!#F|/OQ:Z!#F|,!,4B%!#F|3!s>+!#F|1!s>+!#F|1!s>+!#F|$cQ8~Q8A!s>,!#Fd~!#FdO:1Q4LQ!,]`M!#Fd$:2Q:2!#Fd~!#Fd,|Q<1O!%nt$1!#AD;<0!#AD%OQ!#AD%A!}<~!}<s!#F7$!#ADO!wy+!}<M:4!#AD-:2!}<~!}<4!w]%<!w]&!#AD/!xF%!#AD9<0!#AD%PQ!#AD%!xF~!xF{!#ADN!xFZ!#AD+!xF~!xF6!w]%H!xF,!#AD+!xF%!#AD9<0!#AD%QQ!#AD%!xF~!xF{!#ADN!xFZ!#AD+!xF~!xF6!w]%T!xF,!#AD+!xF%!#AD9<0!#AD%RQ!#AD%!xF~!xF{!#ADN!xFZ!#AD+!xF~!xF6!w]%`!xF,!#AD/PQ:Y!#AD,!,NF%!#AD3!s>+!#AD1!s>+!#AD$cQ92Q8E!s>,!#A+~!#A+P6Q4LQ!,p:M!#A+%7Q:7!#A+~!#A++<9Q<=O!&'Z$=!#;d<<!#;d%S!#;d&E!||~!||t8!#;dT6!||U9!#;d/7!||~!||4S!#;d&E!#;d2!xF&!#;d:<!#;d%T!#;d&!xF~!xF{!#;dO!xFY!#;d,!xF~!xF5T!#;d&E!#;d2!xF&!#;d:<!#;d%U!#;d&!xF~!xF{!#;dO!xFY!#;d,!xF~!xF5U!#;d&E!#;d6QQ:X!#;d,!,bj%!#;d3!s>+!#;d$cQ95Q8H!s>,!#;L~!#;LP;Q4LQ!,}4M!#;L%<Q:<!#;L~!#;L,EQ<IO!&:`$I!#6+<H!#6+%V!#6+&H!|d~!|dt=!#6+T;!|dU>!#6+/<!|d~!|d4V!#6+&H!#6+3!xF%!#6+:H!#6+%W!#6+&!xF~!xF{!#6+O!xFY!#6+,!xF~!xF5W!#6+&H!#6+6RQ:W!#6+,!,qV%!#6+&cQ98Q8K!s>,!#5l~!#5lP@Q4LQ!-+NM!#5l%AQ:A!#5l~!#5l,QQ<UO!&D-$U!|L=T!|L&X!|L'K!|L~!|LtB!|LU@!|LUC!|L0A!|L~!|L4X!|L'K!|L7SQ:V!|4$;Q8N!,zb'!|4~!|4SD!|4$D!|4SEQ:E!|4~!|4/]Q<aO8g0285S=Y!tL$UQ8gQ9NQ9?Q!'tq$8gO2Q2{Q8!+oh$!v~q!'s-[!1$x-{!'r\HS=Z!t=&5~Q60!'rO4S=[f0Q2{!/>D/h!/D8&=\!uv%=\fXO!/o}x!vyA!vg/!w,5!vyn!,tm\s!'w8+S=]!/uF,=]!wjK^!u-&1_f1Q:!1D@$f1!'wI9S=_f!1#0&=\!wc~2PO4Q!|0,jQ9M!|0-j!|0&j!|0vQ=ZQ!zV:!/K=$=!'y4$Q=`fW!zV~!zVlQ=^Q!w}/`!u2~!w}2mQ9L!w}-m!w}&m!w}~!w}6!/Oi$=a!w}&afV!w}~!w}|a!u2~!w}2pQ9K!w}-p!w}&p!w}~!w}6!/T=$=b!w}&bfU!w}~!w}|b!u2~!w}2sQ9J!w}-s!w}&s!w}~!w}6!/Xi$=c!w}&cfT!w}~!w}|c!u2~!w}2vQ9I!w}-v!w}&v!w}~!w}6!/]=$=d!w}&dfS!w}~!w}|d!u2~!w}2yQ9H!w}-y!w}&y!w}~!w}6!/ai$=!,?[$Q=efR!w}~!w}|e!u2~!w}2|Q9G!w}-|!w}&|!w}~!w}6!/f=$=f!w}&ffQ!w}~!w}|f!u2~!w}190Q9F!w},90!w}%90!w}~!w}6!/ji$=!#TG%=gfP!w}~!w}|g!u2~!w}23Q9E!w}-!1xe%93!w}~!w}6!/o=$=h!w}&hfO!w}~!w}|h!u2~!w}26Q9D!w}-!1|g%96!w}~!w}6!/si$=i!w}&ifN!w}~!w}|i!u2~!w}29Q9C!w}-!2$i%99!w}~!w}6!/x=$=!#Z:%=jfM!w}~!w}|j!u2~!w}2!/x7'!x&-!2+p%9<!x&~!x&6!/|n$=k!x&&kfL!x&~!x&|k!u2~2PO4g028VS=l!x/%O2O6!s$<4!s$;Q9PeQ9?Q9QQ8Rg0297S=mQ9;!/}4$Q8OQ9=Q=mQ98!s8'LQ9:!s8$5!s8'IQ97!s8$2!s8'FQ94Q=mQ8~!s8'BQ91!s8${!s8'?Q8}!s8$x!s8';Q8z!s8$u!s8'7Q8w!s8$r!s8'4Q8t!s8$o!s8'0Q8q!s8$l!s8&7{Q8n!s8$i!s8'wQ8kQ=m!-j&%!s;&rQ8hfQ!vS=f0!vI1i2i3HfrpB012ii2j3HRg!s3$j!s+$hf2f0f1O7i2k1H!s9$k!s?%!s+$f!s+$3!0Zz=!4f+$z!2/d&<Q1zO2dO3Q1=eS=n!0B{6!4fb'}!s\-}!20B$=oQ1=e!4fB&=pO!0[rY!0[R91!0O++!0[#951!sH,!0ZW854!sH+!0Z4957!sH,!0Yd85:!sH,!0YN85=!sH,!0Y085!0T-+!0Xj95C!sH,!0XT85F!sH,!0X685I!sH,!0Wx85L!sH,!0Wb85O!sH,!0WL85R!sH'!0H|$3Q!0H|>1?Q2lQ!4a9-RQ2oO3O2Q2qO3S=q!0<B+6f1O2S=r!t9&Z!0CN4!0QOI[Q!{41!zZ%!0I?G[!z6&!sA8!z/%!sA94!sA=7!sA=:!sA==!sA=@!sA=C!sA=F!sA=I!sA=L!sA=O!sA=!y:$Q!0I?O!xx+2sQ8fO3S=s!xi/!z3&!$/l&!s-'!0Q@1!s+212f!s+$3g02:H!z\%O2g02:jS=t!$%N%!s<%3S=ug02;M!sL'S=vO2Q=vQ2lQ=tQ=u!#6X/9@Q20O3S=w!#5Ka8W!#5908X!#5#08Y!#4m08Z!#4[08[!#4I08\!#4708]!#3}08^!#3k08_!#3Y08`!#3G08a!#3508b!~{18c!~i%S=x!~l;!4v~%Q2lg02;jS=y!s7%O2S=zf5g02<JS={!sL&1!3:5'2Q!30T+S=|!s@$!4nU'=}O4S=~Q!s^/2dO1S>0Q3NO4S>1n010!s#$20000S>2O3Q!4x@'>2O3!0VO1=rQ!0XT2S>3!#3zI`!0BD1>4!y7%>5!#4$,3f1!v>@Q=zf9Q=~Q!u356!u306!u3$!#4u<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6<`!0W6ibf1O2S>7!yp1O2O2S>8!#5%\!zV?8V!z;&9!z;R4!z;9:!z;0:!z;'!0R{1!#7W4S>;!uW63O2i2l3FIN!sP$lf1!#6\+=wQ!#3OD=~O3S><!ta,!s7%=O7Q!}f;!}=E><Q>=O7S>>Q!w]`=Yg02<jS>?g02>8S>@!3A['g02?DS>Ap+02Yg02@N!w@$>Q1i!2NJ$!zB$!1NP'!s5&0!/>z&!za&u!s611L!sh'2mc!sJ'4!s/ai!sA7!{lD!s$$S>Bg02@kS>CO3S>Dg02B8S>Eg02CTS>FO4S>GO3S>Hg02D^S>IQ2qg02Elg02F^S>J!25a&g02GlS>KQ!3pr9!s%T79O1S>LO1S>MO1S>NO1S>OO1S>PO1S>QO1S>RO1S>SO1S>TO1S>UO1S>VO1S>WO1S>XO1S>YO1S>ZO1S>[O1S>\O1S>]O1S>^O1S>_O1S>`O1S>aO1S>bO1S>cO1S>dO2S>eg02I:S>fQ24O1O4S>gQ2>Q>?Q!u~'JHQ!ui%!s\%hO1S>iQ!sW-j!sW%g02K:g02LHS>kQ>dQ1QQ3NO3S>lQ>kQ!vU>!sz%mO1S>nO1S>oO1S>pO1S>qO1S>rO1S>sO1S>tO1S>uQ2A!0Re$>vO2S>w!tM+MT!tE'fg02NbQ3e!tv+2S>xO4S>y!uT,4Sg02P0S>zQ>x!uG/{Q2aQ>?O1O3S>|O3S>}O3S>~O3S?0f7!#C+$g02PbS?1Q>GQ>eO2Q!s1&!t>+?2O3eQ!|{-!sE$gO4eS?3Q=Y!tT$HQ>jQ>~!#\UvQ6!$G1wS?4Q2tQ?!ug+iO2O2!u_5j!u_$5!u_-wQ>}!u_q!1{-;!s%+!1t#86O2S?6!2&>+S?7!sP&!s/+!1UI4?6!s/%g02QlS?8!s1%RUQ1iQ3NO2S?9Q7?O3!sU'8!s+$9Q6MO3!1V]'!t?+:!t?':!tr:7O2S?;!s:'N!1tb,!te%@Q6OO3S?<!s}-!sz3!uM0!$F\$O3S?=!#5w0!$Fo'!1tw/Xf2Q7DO4S?>!1WN+Sf3!1Wd&Cf8!1t{%8O2S??!#_C%!$GXA!$G>?5!2=m,38!1mI+?@!$L0+!$HW9!1s&B!2>4XF!u`$Fg02S>S?A!s:$!/vu$!x^$BQ6[!v_$5oQ4N!t|+C!1QHHI!t_[6^Q6aO3S?DQ5o!1@E&b!1v|$?E!$X2G7bQ5!2=D,O7S?F!u#w!1mc$!tcP!1RJ,S?G!xEw!,K8$!1^_%!|u$H!tnH!wD%?HQ5nO3!1q#/O7S?I!tyw!1vC$!1Ju+?J!1sp:;O6S?KO7S?L!x7}!yG+!sSA!zW%!x70M!v<Z!1vY<<O6S?N!|vE!v-E!#4BE!1d^4!}u]7eQ?BO3S?OQ!/eV'?EQ6w!1K7'!zEHE!1Kn%o!s},4OO3S?P!w=+O8S?Q!1[uxi2m4__x!sX%m!s+$!298H!#=0+{!2FJ&?RQ5vQ!/R]$1Jf3Q4bQ3Nf6O2O2Q4M!2GJ%!$e:$1Jf9f8O2Q2cf5!1Mm%Q2tf5!1w'24!1w''6!sM-6!1\{%1_Q6mQ2{Q1Jf8!2Xh+!sk&1!1vT&!tl$Sf?!t#+7[!1\4-f<!1w91B!s0%7Yf!2}4%24!sc-1JQ7kQ3NO2Q!1P'$=!1xm$?TQ2A!tp&Q1JQ?T!1PC$!sV%1Q!#Oa&!#OQ;!s+M!$[U&!1]>Fm!s+$!2<A2!1]J%w!1wV4!1]B&!2hc'2m!5NK&!1]k'1Sfkfnfp!1]W&C!1]\?F!zT$!#F>$!1]\r1J!#F>&dO2S?U!w^+!s<&uO2S?V!w_2V!w_+?U!w_+S?W!#F|4wO4S?Xe!#F|,yQ>|g02Sa!4?x,x!3l#+3zQ24Q3xf{!#GIT!2l@;!s+$!#~CT!#K5R!~/&!$dm1!1Zn,!#8|@P!2zY'Q?PQ!#BE$?BQ5qO3!#5i,!#4`D!#3b&?!s+$!3uq$!1DH$QO2S?Y!w~$Y!#3d$Q2!#w/$3!{{/f0!zi0O!1|I$!$$Sr:Q1pQ4<!4r}$?ZQ?ZQ1_!u+$qQ?ZO1S?[g02U=S?\!4%<,GQ3xO1Q3fO4g02VCS?]Q?Zf0O2S?^O!2k:'2VeS?_f0O1Q>EQ3e!#mO$?`O3O2i2n2bs!vJ$nO2eQ1pQ!tM/?[Q!t@2!{t&Ap+02ZQ>DQ>EQ>FO4S?a!|E$!{i%!tc%Q!tT,Q!tO&?1Q?aQ>xO2O3!#]I%n!#P86yO4eS?b!|:-!#T/'!#P=vQ!#P1A!2g]1jO2S?c!2#B-!sX2g02WbS?d!s1%X!sb$!#`W%O2S?e!#Og$!#O{%!|;$?eQ?cO3!#O#%f!2D_3!2DPE!#NN'4Q!2h=:!s20WO4!2#T35!2D`+!sT-!#O+c!#H#%:O2S?gQ4L!2}D,?h!#Bj_!3-c$?!/Bs'?i!suC!2#YD!2gVD!2f1D!2UZD!sj-!uXF!vO-j!#C?k!1x&@?Q1if4!2vR%!s3$1f5O3Q!2cN'6kf9O2S?k!s3$of;O2S?lQ1_Q?Sf;O2!s\&7!#zX$?m!#?}o!1v1226!1v48Q64f?fG!2b3-!2U$'!#7U$!$;Tr!#5G%`!um&ne!s8'!#?+$xO2Q?2O3S?o!#5N4{O4eQ=l!#5K$O2S?p!$6H+g02XlS?q!sX0!#c@%gQ?0O3O4S?reQ?rg02Z9S?s!sB$!t1-?aO3S?t!s\'{!s/'!#d0'!#dg%Q!#f?&Q>g!#d#+!s$%S?uO3S?vf0O4Q!t\/?aQ?vO4S?weQ?wQ9?!#sj%!$&N&!5j6%!5r?%?xO2S?yQ!6&?-_!sX9I!sX&zO2S?{Q1MO3S?|!sU<P!sU&}O2S?~!6%I-S@0!s\52nO2S@1Q5VO3S@2Q43O2S@!s'$4!38B$ZQ9?Q?|Q@4p+02YQ9?Q@0Q@3p+02X!s4$2Q43f>Q1E!$>O'!t5+!uY$!#;z+[!#;z-@5Q>KQ>_O1S@6O2!u{1?{!s_&@5Q>d!sD4~!sD-i!sD3@1!sD+g02[MS@7Q>uQ>fQ2hO1O2S@8!sY&43!#F0$O2S@9eQ@9eg02\[Q@5!v<&>Q=y!#:e$]iS@:O2S@;!$$^%@:Q1DQ@6O4Q2>Q!s=0IQ>d!s=6PQ>i!s=6QQ@8O4Q2aQ@;!z#-@<O3S@=eS@>Q@=!yg$_Q35Q2{!2nE7!s%~!s%H5!5~F5!s$oS@?O1S@@O2S@A!#Pd$1_Q3?Q2{!#w5+!sE%BO2S@C!sH'1!sH$!#wH'!sI%DO2S@E!sI&2vQ2{!5a/04eO1S@FO2S@GO2S@H!sQ&6AQ2{Q1L!sm&IO2S@J!sB&4i!wb$!47}&!v:+!5Sd$F!uC1KO2S@LO2S@M!se&!3:U&Q!sB%NO2S@O!sB32wO2S@PO2S@Q!sB35zO2S@RO2S@S!sB3!t_/2!61F'S@TO2S@UO2S@VQ1_Q!s_%!s2%!se0!vN$WO2S@X!sB&!$Kf$2iO2S@Y!sM$i!v3&ZO2S@[!so,!t\+!sY$g02_7S@\Q1iQ3eQ>CQ24O4S@]O2S@^Q2{Q@!63Q&@?!ts%_O2S@`O2S@a!tK0!sk&!2cd$!sp,bO2S@c!sp$bQ!sc%dO2S@e!sc7f!s^,fO2S@g!s^$f!s^&hO2S@i!s^7g!s^,jO2S@k!s^$j!s^&lO2S@m!s^7h!s^,nO2S@o!s^$n!s^&pO2S@q!s^7i!s^,rO2S@s!s^$r!s^&tO2S@u!s^7j!s^,vO2S@w!s^$v!s^&xO2S@y!s^7k!s^,!ym${!s^$z!s^&|O2S@}!s^7l!s^,~O2SA0!s^$~!s^%A1O2SA2!s^676!s^+A3O2SA4Q2{QA3!s^&5O2SA6!s^77!s^,7O2SA8!s^$7!s^&9O2SA:!s^78!s^,;O2SA<!s^$;!s^&=O2SA>!s^79!s^,?O2SA@!s^$?!s^&AO2SAB!s^6>L!s^,CO2SAD!s^$C!s^&EO2SAF!#<k$AGO2SAHO2SAIO2SAJO2SAKO2SALO2SAMO2SANO2SAOO2SAPO2SAQO2SARO2SASO2SATO2SAUO2SAVO2SAWO2SAXO2SAYO2SAZO2SA[O2SA\O2SA]O2SA^O2SA!tX$`O2SAaO2SAbO2Q9?Q35Q@A!$ZSy6rp,1Sp+02E!$Z:~!$Z:;!#S4TQ1!%@d~!%@d1!#my%!06S'Ac!27+J!%AF$!#w@$@@O2SAd!sk+e!-9fO!06^%Q1Jf0!#gg$!2zo%2{f!#<;$!#Kz3Ff0Q35!xH~!$bT%9?Q@CQAb!zd$?Q@B!zdz3A!#fP++02A!zi~!zio!3/ENhO2SAf!$&#&=!#Zz0!$%]'Ag!#Y|8Wf5Q6U!#YF>Xf5!2Z#%!#YAD!$$jD!#WHf!3,Z:e!#sqF4HQ?H!#sq$!3/^M!3=4P!#w@[!#}R'SA!t?,Ae!#Y,sB!3/>@{Q24f4O2SAiQA!0HZ&4`f4!#s$$Q1_f9!#3_%3f4!#3^+!#Y9':O2SAjQ?RQ2{f7!#3q0!#Y9m!s+$!#q~%3?!2PM=!2PF0nfqp+01G!~p$p+02E!#q`0!3<[_!s+$!#5K<EQAaQ9?Q31Q@D!#5Kz2!6,X,+02I!#5L~!#5Ls!#|U8!#iN:AfQ!$8C$!3=q;!#5D06!#5,+3!#gM-!#5V3!sO+Sf6Q7D!#5V~!#5V0!#3,E!#hc%CO2SAk!#38'l!#66Zb!3=S$Am!sg[g!#6wF6^!#6wV!$5%\!v8-n!$9zG!t9:?K!#C6Do!#7`+!t6E!w--!#8%2!$-Ke!#81/i2o4__p!3OD$o!|qB!#j<$6jQ?kQ1_f!3a6&8f5!#80+!$+H$=!#8R$?!$,[$7!$,=09O2SAo!$,0${f8!#8KT!#8QHR!#8W4!s+$of0Q31!#8`4!$'`,!#8i5!#6,&!$'U$!#8l2+02I!#k?%!#5v$!#8jxHQA`Q9?Q2vQ@G!%&Jzx!#^k+p+02N!#N{~!#N{~!#N{~!~1%:?!~15!#NxLF!$I$'!#NrVf0Q2w!#Nj,F!#Nj92v!x=~!x=,!z_&JQA_Q9?Q6AQ@I!$$\~iQ!#Kv4W!2~_6!s63U!#=>$SAp!#=Ad!$M][?JQ5pO7SAq!sgZ!$Cn<6O6O7SAr!#9ZCq!zqI!#;q$7e!zi+!#9~Y!#|~9!#Jh$2O2SAs!$@e+4`f3O2f5O2SA!5#;&!38q%Auf7O2SA!sQ$6k!s3%w!#_u%1Jf5f6O2SAx!#9IE!#976!35};!$='/!#J>-!#J9%O!|_%!#Gh~!#GhiQ!#G_@?c!$Z03v!$ZD4AfO3Q!$YC1!#VI+y!$Xr<!$0u+!}cC!#VS$SAz!}f%{!}ff!$W{]!$<W+?H!$Wk3Q6cO7SA|!#F&|!3%6I!t|&b!$Sz'!#EL,SA}!#3t\A!uW$~!#5F\6eO7SB0!#3{H7eQ5sQ!#c]'!#X$o!{j8!#Wj'1Jf2!$Mg%!$Li$4MO2f6O2SB!4DI+!3=1${!$MN$!$L|+5O2O2SB2Q1_QAu!#XM&!#e--SB3!#4e%:O2SB!#om$x!#G#H!$2SL!$K72!$K$-!#4v2sp+01F!#4v-!#4d$!#>]xMQA^Q9?Q4iQ@LQ?4!#Uw|!#dKEv!#Uw+!#d@7!#4r8!#4K%2Q6Y!#4r-Uf5Q!#4X$!#4Ud!#TV\c!#3hW7!1<9$!1tK$f!#El'!}i$!#Rs[!#UIH4!$aT+!$`D'!#UIx!$aQ$!3Tb+7RO7SB5!t9ZAnQ?K!twE!t--!#J6LK!#J6,!#UOi!#fT0B012oi2p4__p!3}_$p!|IB!#fd&f!%3y$tf3!y?$f8!#U/%f:!#5e%3!#5e,!$\%+~!3}8&6mf>!s0&n!s0$!#f{$K!#f{~!s+$o!s+$p!#C]+iQ4vQ4s!$AN9!#61/fnfq!#5~+!#C{0!#5_$!#6'xOQA]Q9?Q5uQ@Ng02_SSB6Q1iQ2tg02`A!s1+a6O3SB7!$#g$B8Q4Rg02a[g02bAO2SB9!sw&QQA\!sw'PQB8Q!s@+SQA[!s@'R!s@'SB:!sC$VQAZ!sC'U!sC,;!s`'YQ!sO,XQ!s>&XQAW!s['W!t:0[QAV!s/$YQ@Z!#U\~!#U\M!/<'P5g!#TfV!/<$'6i!#TY6!/;ry!w#~!w#P!/;CI5g!#D#1!w#OpQ2{Q6i!$$F9!/;;y!{<&VQAUQ!{z,T!{z'aQAS!s/$^Q@`Q!}v'QB7Q@]O4!{|,eQAR!s/$cQ@d!sN1b!sN/iQAQ!s/$gQ@h!sN1f!sN/mQAP!s/$kQ@l!sN1j!sN/qQAO!s/$oQ@p!sN1n!sN/uQAN!s/$sQ@t!sN1r!sN/yQAM!s/$wQ@x!sN1v!sN/}QAL!s/${Q@|!sN1z!sN-A2QAK!s/$0QA1!sN1~!sN/6QAJ!s/$4QA5!sN0A3!sN/:QAI!s/$8QA9!sN17!sN/>QAH!s/$<QA=!sN1;!sN/BQAG!s/$@QAA!sN1?!sN/FQ43!s/$DQAE!sN1C!sN'!$M9+!s$WQ!$A}0bgSB<!$Mo%\!$Mo-B=Q>_O2SB!#<n$QB>!|?$O!$<g0B<QB=Q>`O2SB!4p^%B?!sO>aO2SB@!sO&@!sO>bO2SBA!sO&A!#d4$!sO8cO2SB!$rv%BB!sx>hO2SBC!sO&C!#Av$!sO8mO2SBD!sO&D!sO>nO2SB!4qR%BE!#e>&!sO6oO2SBF!sO&FQ!4Yf$!sO7pO2SBG!sO&GQ@T!sO;qO2SB!4qx%BH!sx>rO2SBI!sO&I!sx>sO2SBJ!sO&JQ1D!sO;tO2SB!4rF%BK!w7=3dQ>tO1SBLO2SBM!sW&M!tQ=3dQBLO1SBNO2SBO!sW&O!uS=3dQBNO1SBPO2SB!4r/%BQQ@_!sW>PO1SBRO2SBS!sW&S!sWARO1SBTO2SBU!sW&U!sWATO1SBVO2SBW!sW&W!sWAVO1SBXO2SBY!sW&Y!sWAXO1SBZO2SB[!sW&[!sWAZO1SB\O2SB]!sW&]!sWA\O1SB^O2SB_!sW&_!sWA^O1SB!~e$a!sW&a!sWA`O1SB!~D$c!sW&c!sWAbO1SBdO2SBe!sW&e!sWAdO1SBfO2SB!&a7%Bg!sWAfO1SBhO2SBi!sW&i!sWAhO1SBjO2SBk!sW&k!sW'!$[[+!s$WSBleQBleg02d1QB=!$\2%6sQ1iO2SBmQ={!s4%Q>_Q@@O4SBnQ2>Q!s@0`!s@&o!s@4a!s@&p!s@4bQ@FO4SBq!s@4c!sZ&r!s@4hQ@KO4SBs!s@4m!s@&t!s@4nQ2wO4SBu!s@4oQ5zO4SBv!s@4pQ@TO4SBw!s@4q!sZ&x!s@4r!sZ&y!s@4sQ1DO4SBz!s@4t!u`&{!s@3BL!st&|!s@4N!tP&}!s@4PQ@_O4SB~!s@4R!s@%C0!s@4T!s@&1!s@4V!s@&2!s@4X!s@&3!s@4Z!s@&4!s@4\!s@&5!s@4^!s@&6!s@4`!s@&7!s@4b!s@&8!s@4d!s@&9!s@4f!s@&:!s@4h!s@&;!s@4j!s@&<Q2aQBmO1SC!%Gb1!s$QSC>O2SC?eSC@QC?Q9?Q1!4lc+!$~0$f0O2SC!#?w%CA!#:3%SCBpB112!#B4$!sZ2!$\A$!s_%!#?^%CC!s_+D!s_%SCE!sb7f!s]%!#>r%C!#>r&SCG!s]'H!$U?$CIO2!$h&$e@SCJQ3zf0O2QCBepB0124Q9?QCEQCIQ1iQCJg02f^!$,y&!sO$D!sO/HQ43!sO%Q!5x#'!sM%G!sM'!#ET&!u+2g02hBSCK!#Dy%^!#Dy-CL!v_%3SC!#>E%CM!uG&!v\9CKQCL!v_-3SC!51z%CN!s_Gf!sZ%!#?%%CO!sZ1!#7A&SCPeQCPeg02iM!u-&]!u--!z633e!~B$!s=4!$aq%!sB8f!s=%!z^+2SCQeSCRQCQQ9?g02j\SCS!$r_+CLQ={g02kjSCTQ2lQ>vQ2qO4SCUO4SCVQ1_Q!sV4Q!sQ&l!sQ&WO4SCX!sQ@kQ>uQ7p!%ZO$CYQ4SO4SCZO4SC[!s_FuQ7pO3SC\!s_&]O4SC^!s_FyQ7uO3SC_!s_&`O4SCa!s_F}Q7yO3SCb!s_&cO4SCd!s_E82Q7}O3SCe!s_&fO4SCg!s_E4~Q82O3SCh!s_&iO4SCj!t@F9Q4~O3SCk!s_&lO4SCm!s_F=Q89O3SCn!s_&oO4SCp!s_E3GQ8=O3SCq!s_&rO4SCs!t@FDQ3GO3SCt!s_&uO4SCv!s_E2XQ8DO3SCw!s_&xO4SCy!s_FwQ2XO3SCz!s_&{O4SC|!s_FAQ2wO3SC}!s_&~O4SD0!#5[$D1O2SD2O2SD!s5$4O2SD5O2SD6O2SD7O2SD8O2SD9O2SD:O2SD;O2SD<O2SD=!$c%$!#3G$8NO2SD>Q2tQ5UQ50O2SD?Q<]!#^^A!#^L-!#^j4!#^^~!#^^9hQ!/r{-SD@!/r~X6!58\$SD!1KY$SDB!#^o~!#^o2!#7}'!%;8$CL!%D-$D!0:G$SDDO2SDE!ty&DC!%D4$!tv%FO2eg02m6SDG!s_$vO2eQ2lp-0Q2:!yp&CUO3g02nASDH!z:027!sH-SDIO4Q!sm%DIO2!%uJ,101eQCVeQ9?QCXQD=!y_,3xO!%Ev&1L!%FD$!&EOt!$:J=!$9n~!$9n+!$9OD!$8pr!%SN+!$8pq!$8f$AtQAvQ!$87,QAx!%Jq%!#suW!$86Hp!#s>$Ip+02G!$86~!$86A!#4uT!#xS6!$7<+!$6Kf!$5DD!$3vD!$3WD!$38J!%[d$!4lRx!#|A:B1QB2QB3QB4!#3X%Ax!#3X+!#{Lj!$2/Opfup+01H!zo/!$2/z!#8T5dO2SDJ!}N&!#8N&J!v2,O2e!#7W%>l!#8F6WO3Q!#8A;WO3SDK!#8A+K!#8A5X!#8A$[QD<Q!%5j$!tq%7qO2QD?!#[w$2t!#H0%2SDLQ!6Jn%2oKSDM!tI,7rQ3lO4Q4SO3SDN!#8pC!}YRQ1!$Qdm:dQ:mO7SDO!|],!sP:fQD@!#w>D!{J$_Q:gQ:oO2SDP!s4$jQDB!#w@0!'D3%!200%2SDQ!sl$!#5sr9?QDLQDN!$X@q!wF3!$8&%!%Y}H9WQ5oQ5f!$Bu'!vn9QDLf!4VW$!v3rg030KSDR!zp-qQ3lQ:lQ:rg031`g032KSDS!#Rg'3l!}K&!6LB%!#C3$Tg032eSDU!#Ry%DSQ6tQ2tg033J!sb+!sZ'!5]4%!6K_+lQ2A!s<&!sv%VO<!wn~!wnT5!1Z}$w!wnDT!wnyO4SDWQ1=!#4#&q!&?I$f0O2SDX!#XW$DXQ:sO2O2fQf1g033lSDY!sW31O2SDZO2SD[!sZ$Z!sZ$SD\!#5'$!s<+!29?$!%e_$O2SD]g034SSD^QD[QD\!sO31if!49W$4Q2AO1SD_O2SD`O2g035<SDaQD[O1QDU!#;>%2{!sY0!&HK&DaQ2{f!#_;$DbO1i2q1y!sK$q!sQ%SDcQDZQDZ!yC&!uA%dQ:sQD`g035ZSDeQ!#<S11!%bw$!t>,!s1:J!sS&!t%$g036@!s7%g036cQ1J!tg%O4O2i2r1!%q6$!&_M$QSDf!2KA%!tf%7qO2Q70QD_g037G!{{&!s%%6tQ6t!tR:6s!sg&!0E[&!s>&!|/%DVO<SDgOBO<!&a,$QD]!|4r!we&!%g|<!#9JP!#5S@XQ!4nsMFQ5sQ9Z!$Ce5!tI97m!swG!5e#'O7SDh!#CoH!x9'!|h$9Y!4Im${f1Q9[O!#sT%7nQ2{f2QD!|O$SDi!#C64f0!}I&@O2p,2spf>O3SDj!t>$!#3Eqi2s3Hx!#4H$sO2i2t2Hx!uC$t!yw%O8!$+k2!#S{%7pO2SDkO2QDF!#3%%!#@{%Q!#@v-1GQDkO1g037lSDlQ2cQ2h!sc$O1!#A5%!#C>%!#Bv0CYO4!#CG4Z!#CG>ZO3SDm!#CG+m!#CG5[!#CG$^QD;!#CG0v!#:Z$7!1AR$!#CO+u!u_&n!uR67w!#CJ-o!#CJ~!#CJL!#C'Eu!}4G!#LZ+!#CUG!#CJ%wQ2tQ:!'#P$!#CR0Q!#CC}nQDo!#CC~!#CCS\Q5oQ9W!#>SCn!#>SxQ!#C>/vQ3lQ:xQ:zQ!#>i/vQ!#>_-{!#>_&Q!#>Z+v!#<5%p!#>P&{O2SDq!~M&p!#>#,v!#>P,rQD^QDpQDq!sJ3!#>;$sO2QDaQDp!#>6?!#=f'DdQ:{QDsQ!#=V^Df!0M3%!#<t%v!#<t&Q!#;|0r!#;|~!#;|~1iQ9]!#;|T_!#;|4!#;3X^!#;3,!&]l$!#:y6Q!#:dx!s+$s!#AJ%!#:WCuO2SDt!#8>$Dk!#8>,!#8371GQDtO1Q!#:Z$7p!sf$!#:ZA\!#:Z6]!#:Z>]O3SDu!#:Z+u!#:Z5^!#:Z$aQD:!#:Z0z!#:Z%v!#:Z1y!ub&v!#:Z6{!#:Z-w!#:Z~!#:Zn;1!{jG!#:ZW;3Q2tQ:v!#:Z~!#:Z5vQDw!#:Z~!#:ZSaQ5oQ9\!#:ZCv!#:Z~!#:Z&zQ3lQ;4Q;6!#:Z0z!#:Z-;7!#:Z5z!#:Z%x!#9x%;7O2SDy!~H&x!#:6,z!#:Z,zQD^QDxQDy!sJ3!#:Z${!#:Z%x!#:ZK;7QD{!#:ZczQ7z!#:Z&z!#:Z9z!#:Z~!#:Z~1iQ9b!#:ZTd!#:Zjc!#:Z,e!#:Z~!#:ZdyO2SD!,X2%Dt!#:Z-v!#:Z9|!#:Z+u!sf$!#:ZA_!#:Z6`!#:Z>`O3SD}!#:Z+}!#:Z5a!#:Z$dQD9!#:Z0~!#:Z%z!#:Z1}!ub&~!uM680!#:Z,E0!#:Z~!#:Zo=!{jG!#:ZX?Q2tQ;2!#:Z~!#:Z5~QE0!#:Z~!#:ZSfQ5oQ9a!#:ZC~!#:Z~!#:Z&~Q3lQ;@Q;B!#:Z0~!#:Z/C!#:Z5~!#:Z$E1!#:Z&CO2SE!|+&!s<+!2Q%$!#:Z'E3QD^QE1QE2!sJ3D_O2SE4!#:Z$E1!#:ZLCQE4!#:Zc~Q7~!#:Z&~!#:Z8E3!#:Z~!#:Z~1iQ9g!#:ZTi!#:Zjh!#:Z,j!#:Z~!#:Zd}O2SE5!#:Z%|!#:Z-~!#:Z8E5!#:Z+y!sf$!#:ZAb!#:Z6c!#:Z>cO3SE6!#:Z'E6!#:Z5d!#:Z$gQD8!#:Z/8!55N&~!#:Z0!$Di$2SE7!#:Z64!#:Z-8!#:Z~!#:ZoI!{jG!#:ZXKQ2tQ;>!#:Z~!#:Z4E7QE8!#:Z~!#:ZSkQ5oQ9!#~/CE7!#:Z~!#:Z%!/%:$;LQ;N!#:Z/83!#:Z/O!#:Z483!#:Z%9!#:Z&OO2SE!6/=%!s<+1JQ83!#:Z,;QD^QE9QE:!sJ3!#:Z$<!#:Z%9!#:ZLOQE<!#:Zb!/+=$!#:Z$!~M$!#:Z6;!#:Z~!#:Z~1iQ9l!#:ZTn!#:Zjm!#:Z,o!#:Z~!#:Zc8!zc$!&mB%E5!#8>,!#8371GQE=!#:Z+}!sf$!#:ZAe!#:Z6f!#:Z>fO3SE>!#:Z+>!#:Z5g!#:Z$jQD7!#:Z0!6N~%83!#:Z0!$Wd$2SE?!#:Z67!#:Z-@!#:Z~!#:ZoU!{jG!#:ZXWQ2tQ;J!#:Z~!#:Z5?QE@!#:Z~!#:ZSpQ5oQ9k!#:ZC?!#:Z~!#:Z&6Q3lQ;XQ;Z!#:Z06!#:Z/[!#:Z56!#:Z%A!#:Z&[O2SE!&xU%!s<+1JQ86!#:Z,CQD^QEAQEB!sJ3!#:Z$D!#:Z%A!#:ZL[QED!#:Zc6Q86!#:Z&6!#:Z9C!#:Z~!#:Z~1iQ9q!#:ZTs!#:Zjr!#:Z,t!#:Z~!#:Zc4~O2SE!+hX%E=!#:Z-?!#:Z9E!#:Z'82!sf$!#:ZAh!#:Z6i!#:Z>iO3SEF!#:Z+F!#:Z5j!#:Z$mQD6!#:Z0:!#:Z%6!#N619!ub&G!#:Z6;!#:Z-H!#:Z~!#:Zoa!{jG!#:ZXcQ2tQ;V!#:Z~!#:Z5GQEH!#:Z~!#:ZSuQ5oQ9p!#:ZCG!#:Z~!#:Z&:Q3lQ;dQ;f!#:Z0:!#:Z/g!#:Z5:!#:Z%I!#:Z&gO2SEJ!~H&I!#:6,:!#:Z,KQD^QEIQEJ!sJ3!#:Z$L!#:Z%I!#:ZLgQEL!#:Zc:Q8:!#:Z&:!#:Z9K!#:Z~!#:Z~1iQ9v!#:ZTx!#:Zjw!#:Z,y!#N6~!#N6d9O2SEM!#:Z%E!#:Z-G!#:Z9M!#:Z'4~!sf$!#:ZAk!#:Z6l!#:Z>lO3SEN!#:Z+N!#:Z5m!#:Z$pQD5!#:Z0>!#:Z%:!#:Z1=!ub&O!#:Z6?!#:Z-P!#:Z~!#:Zom!{jG!#:ZXoQ2tQ;b!#:Z~!#:Z5OQEP!#:Z~!#:ZSzQ5oQ9u!#:ZCO!#:Z~!#:Z&>Q3lQ;pQ;r!#:Z0>!#:Z/s!#:Z5>!#:Z%Q!#:Z&sO2SER!~H&Q!#:6,>!#:Z,SQD^QEQQER!sJ3!#:Z$T!#:Z%Q!#:ZLsQET!#:Zc>Q8>!#:Z&>!#:Z9S!#:Z~!#:Z~1iQ9{!#:ZT}!#:Zj|!#:Z,~!#:Z~!#:Zd=O2SEU!#:Z%M!#:Z-O!#:Z9U!#N6+9!sf$!#:ZAn!#:Z6o!#:Z>oO3SEV!#:Z+V!#:Z5p!#:Z$sQD4!#:Z0!,Hr%8>!#:Z0!%8U$2SEW!#:Z6B!#:Z-X!#:Z~!#:Zoy!{jG!#:ZX!0H[$n!#:Z~!#:Z5WQEX!#:Z~!#:ZR:0Q5oQ9z!#:ZCW!#:Z~!#:Z&AQ3lQ;|Q;~!#:Z0A!#:Z-<0!#:Z5A!#:Z%Y!#9x%<0O2SEZ!~H&Y!#:6,A!#:Z,[QD^QEYQEZ!sJ3!#:Z$\!#:Z%Y!#:ZK<0QE\!#:ZcAQ8!$v,&!~M$!#:Z6[!#:Z~!#:Z~1iQ:1!#:ZS:3!#:Zi:2!#:Z+:4!#:Z~!#:Zc3GO2SE]!#:Z%U!#:Z-W!#:Z9]!#:Z+=!sf$!#:ZAq!#:Z6r!#:Z>rO3SE^!#:Z+^!#:Z5s!#:Z$vQD3!#:Z0!#d-%8A!#N61D!ub&_!#:Z6F!#:Z-`!#:Z~!#:Zn<6!{jG!#:ZW<!/rP$z!#:Z~!#:Z5_QE`!#:Z~!#:ZS5Q5oQ:0!#:ZC_!#:Z~!#:Z&EQ3lQ<9Q<;!#:Z0E!#:Z/<!#:Z5E!#:Z%a!#:Z&<O2SE!9Ui%!s<+1JQ8E!#:Z,cQD^QEaQEb!sJ3!#:Z$d!#:Z%a!#:ZL<QEd!#:ZcEQ8E!#:Z&E!#:Z9c!#:Z~!#:Z~1iQ:6!#:ZT8!#:Zj7!#:Z,9!#N6~!#N6dDO2SEe!#:Z%]!#:Z-_!#:Z9e!#:Z'3G!sf$!#:ZAt!#:Z6u!#:Z>uO3SEf!#:Z+f!#:Z5v!#:Z$yQD2!#:Z0H!#:Z%E!#:Z0!%^K$2SEg!#:Z6I!#:Z-h!#:Z~!#:ZoB!{jG!#:ZXDQ2tQ<7!#:Z~!#:Z5gQEh!#:Z~!#:ZS:Q5oQ:5!#:ZCg!#:Z~!#:Z&HQ3lQ<EQ<G!#:Z0H!#:Z/H!#:Z5H!#:Z%i!#:Z&HO2SEj!~H&i!#:6,H!#:Z,kQD^QEiQEj!sJ3!#:Z$l!#:Z%i!#:ZLHQEl!#:ZcHQ8H!#:Z&H!#:Z9k!#:Z~!#:Z~1iQ:;!#:ZT=!#:Zj<!#:Z,>!#:Z~!#:Zc2XO2SE!0~d%Ee!#:Z-g!#:Z9m!#N6+D!sf$!#:ZAw!#:Z6x!#:Z>xO3SEn!#:Z+n!#:Z5y!#:Z$|QD1!#:Z0K!#:Z%H!#:Z1w!ub&o!#:Z6L!#:Z-p!#:Z~!#:ZoN!{jG!#:ZX!-W1$C!#:Z~!#:Z5oQEp!#:Z~!#:ZS?Q5oQ::!#:ZCo!#:Z~!#:Z&KQ3lQ<QQ<S!#:Z0K!#:Z/T!#:Z5K!#:Z%q!#:Z&TO2SEr!~H&q!#:6,K!#:Z,sQD^QEqQEr!sJ3!#:Z$t!#:Z%q!#:ZLTQEt!#:ZcKQ8K!#:Z&K!#:Z9s!#:Z~!#:Z~1iQ:@!#:ZTB!#:ZjA!#:Z,C!#:Z~!#:ZdwO2SEu!#:Z%m!#:Z-o!#:Z9u!#:Z'2X!&Q=$!#:Z@z!#:Z6{!#:Z>{O3SEv!#:Z+v!#:Z5|eQ9?QD0!&Wi%1_Q!&&g$8K!#:R1A!uZ&w!#:R6O!#:R-x!#:R~!#:RoZ!{bG!#:RX\Q2tQ<O!#:R~!#:R5wQEx!#:R~!#:RR6wQ!'AA-!#:R<w!#:R~!#:R&NQ3lQ<]Q<_!#:R0N!#:R/`!#:R5N!#:R%y!#:R&`O2SEz!~@&y!#:-,N!#:R,{QD^QEyQEz!sJ3!#:R$|!#:R%y!#:RL`QE|!#:RcNQ8N!#:R&N!#:R9{!#:R~!#:R~1iQ:D!#:RTF!#:RjE!#:R,G!#:R~!#:RW!&6x$Eu!#:?-w!#:?8DD!#:?+!5nD$!#:?A}!#:?6~!#:?>~O3SE!%:[+E!%:[5D0e!&jZCg038L!t11>Q=y!t4%O2SE~QCUQ2>QE~QCW!s/'Z!s/']!s/'`!s/'c!s/'f!s/'i!s/'l!s/'o!s/'r!s/'u!s/'x!s/'{!s/'~Q2aQE~!,&?BSF0O4SF1eSF2QF1g039[SF3p,2fxQ1Vg03:mSF4Q3d!s%ZBjO1!s$GSF5Q2>Q2lQ2q!s/34SQ2aQ2l!uC'SF!6S|$qQ@:O1Q?]Q@:!+C4$2a!s<'O1O3SF7Q@<QC>QF0p+02_Q>BQ>C!&Nw$Q1!9|B/g03<ISF8Q>fQ1}O1SF9Q2>!t#$K!%zR$!s4&f!+P,'1SF:!s<'u!sS-gO1SF;!s7-hO1SF<!s7'JQ=}Q@6O2SF=!s:&@7Q@6Q>fQ4MO1O2SF>!t<,!+3e$!9M'%F?O1SF@!t&-lO1SFA!s7,76O1SFB!t#'6!s@'d!s/'i!tB31B!9JM01!7|U$!w^+CO1SFD!tf%E!u|-4!v2,x!sz33K!sV%F!u>1!t51FC!t5/GO1SFHO1SFI!uD,>QO1SFJ!s7-RO1SFK!s}-DO1SFL!tf-5!t,$!u9$SFMO1SFN!sD,62O1SFO!sw-VO1SFP!uN9KQ>XO1SFQ!sE,=|!sE+@7g03=X!s[+!z@$>fQ=}O1O2!sx-w!yT/1BQ39O1SFR!s</3N!yx0DO1Q2a!{/%!}b-SO3!s$WSFTQ2>g03>fSFUg03@2SFV!&ME%3l!u^$ZO1!&W>$FUQ!sB&w!sB'Y!sB5XQ3lQFQ!s=28D!sY'W!sY43G!sY$P!sY3=!sY'U!sY489!sB'T!sB44~!sB'S!s^52!t9$K!s=27}!s=$J!s=3y!s=$B!s=3u!s=$A!s=3p!tF&3!7zG%!tK$aQFU!#6i>SFWQB!y{$BmQ!&kI'!&k8'!&k#'!&jn'!&j]'!&jL'!&j;'!&j&'!&iq'!&i`'!&iO'!&i>'!&i,'!&ht'!&hc'!&hR'!&hA'!&h0'!&gw'!&gf'!&gU'!&gD'!&g3'!&fz'!&fi'!&fX'!&fG'!&f6'!&e}'C<!s/&!&^v-@_!&^v<!sB8f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=876!s=97!s=98!s=99!s=8>L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9!&p$$Q!&n1`!s$cSFXQ2>QCTQ>v!s/'l!s/&CY!s/'\!s/'_!s/'b!s/'e!s/'h!s/'k!s/'n!s/'q!s/'t!s/'w!s/'z!s/'}Q2aQCT!#5z@Y!s,%ZQ!#Gs'CTO2SF[Q!&`t$!u4%>vO!#6p$[!#Cj$\QFY!sX&!s%%@:Q1iO2SF]Q6sO2SF^Q@:O2SF_Q={Q!s4$!s/$]Q6sQ={!sV%!,Dj$O4!+ou$>x!t2&_!t2%`O9SFaQ?vQ4RQ=yg03A>SFbQ4<!+_W$2SFc!sz$!s9+QF!+_J%FdO2Q1?QFcg03BMSFeQ1VQF4QF5Q4SQF6QF7g03CTQ1z!#F+%72!t_$BO2QF0O5SFfQ!+`h&8QFdO3dQ4Tg03DfSFgQ16f0O1Q16f1!8x~$1?Q16f2O1f1f!7L`&iQ2?f3!7{3$?!;KH$O3SFh!#P6$!sI,!$Fr%?f2f0O2!sc&6f3O1!sA$!,V1%SFiQFh!sB&4O1!t$$!sB&g03EDf2!tJ%f0n20!#Mv&12!s-%0i2u2!7Q4%ui2v2!7Q3%!7Q-$QSFjQ!uM4FipB112u!s+$v!s+$QSFkf0Q1<Q1{Q1GQ1zO1SFl!#Ve%1z!w=%1!,Y;'{!uO$Q1<QFlO2O3dO!7w{$kSFmf4f3!u&&L!,T_,_g03EhSFn!&rU%`!&t]-Fog03G3SFpQFaO1SFqf!76_&!,m~-g03H=SFrg03IKQ@<g03JYO2SFsQFqO!wW$qO3SF!,f}$!;g<$f!yh$uQ>7O3SFv!#T{,1!tc%KbSF!9|0+QFoQFaO4!,Yd%>4!,v-'0!+b;%!tz$LlSFx!tz&yO2O1g03N4SFzQF!,g,%g03OASF{!sK&|O3!6|y%!#\N$!wf$3O2!v@/Q!v;+a!v;0}Q!v-0!uU+Fu!+fM%!9Xz%SF~!uU2Q!uP0}!uP/!,cf,!9^p1SG0!uk5}Q!u^%QFzQF}!sx'!uL9!,e,Ic!tE31!,]p$G!#i+$!s+%!,Zn7=|Q=}O7SG!v1%!,dV8c!,dV<c!,dV<c!,dV<c!,dV<c!,dV<c!,dV<c!,dV<c!,dV<c!,dV<c!,dV<c!,dV<c!,dV<c!,dVie!}<$G4!,dV5G5!yQ-!|#-f0!{{3c!{{/G6!{{=G4O3SG7!{r?G6!{r/G1!{W4G6!{W-G6!{W;!to0d!to08QFq!8q{$!to1!v3+f!}l&G9!tx@8!}l:d!|M3:!-'a-!u;%8!u;/8!u;9!}dJg!t=3;!}d&<!}d,!}F@g!}F=g!}F=g!}F=g!}F=g!}F=g!}F=g!}F=g!}F=g!}F=g!}F=g!}F=g!}F=g!}Fj!8wM$G=!}F7>O!}F;!{O+f!{O0?QFqf3!{O5=rQG=O3SG@!{F?!sx%g!sx0A!}S0;!{>+4!{>'A!{>/A!{>;!t]1!7Oq'j!}-'B!tfEh!tf0C!}A:h!|&3D!u%+5!u%'C!u%/C!u%7!}?Jk!t;3E!}?&F!}?Jk!}?=k!}?=k!}?=k!}?=k!}?=k!}?=k!}?=k!}?=k!}?=k!}?=k!}?=k!}?=k!}?jmf!7QG7SGGO!}<;!{:0!7K'&!:{@%SGH!{:Ek!{:0I!|z0E!zw+8!zw'I!zw/I!zw9!t57l!t50J!|I:l!{43K!tP+9!tP'J!tP/J!tP5!|GJo!t93L!|G&M!|GJo!|G=o!|G=o!|G=o!|G=o!|G=o!|G=o!|G=o!|G=o!|G=o!|G=o!|G=o!|G=o!|Gi31!|G;N!|G<!za5n!za0O!{p0L!zF+<Q!,49-o!sZ0P!zY/P!zY7!zD230!zD3Q!t7+!9OV$}O1SGR!-9%Y!w1-30!7r:B30!7r:B30!7r:B30!7r:B30!7r:B30!7r:B30!7r:B30!7r:B30!7r:B30!7r:B30!7r:B30!7r:B30!7r:,!y=&SGS!$1]+!z>%!y,2!z>'30!z>0TQF9!z>+T!z>'W!z>>1!7k29>Q!z3h1!z3D1!z3D1!z3D1!z3D1!z3D1!z3D1!z3D1!z3D1!z3D1!z3D1!z3D1!z3D1!z35!#6:$ef0O1SGUQGSQFjQ!#a>'~QGR!#a6&}!#a62~O!#a6&GRO!#a6/GV!#It&oQGRO3SGWQ!9^P$GRQ1=!zN53!zN:@f0!zMf3!zMD3!zMD3!zMD3!zMD3!zMD3!zMD3!zMD3!zMD3!zMD3!zMD3!zMD3!zMD3!8$n-GX!zP+012@f1Q1~f0O6SGY!yF52!yF:?Q1~!yGf2!yGD2!yGD2!yGD2!yGD2!yGD2!yGD2!yGD2!yGD2!yGD2!yGD2!yGD2!yGD2!#;{6ZfJf@QGXf0Q4RQ1tQGXO2SG[Q9?g03PJSG\f@!#r#+=Q1@f!9w8&62!,RO$G]O2SG^Q1GQ26O1SG_O3SG`!sZ81BQ2eO!<H^%GaO2SGb!s_$4O1O3SGc!s\22YO2SGd!sI/e!sI3^O2SGfQ1GQ=|O1SGgO3SGh!sL3`O2SGi!sL$}O1SGjO3SGk!sI0@O2SGl!t:$!$;['GmO3SGnO2SGoO2SGpO2SGqO2SGr!'Y9$!sg-?xO2SGs!,VY,SGt!tV2?zO2SGu!,VK$Gv!sD3}O2SGw!,V:/Gx!vh;1W!vh+yO2SGzQ1G!9@z&FDO2O1SG{O3SG|!sh82w!sc&!tC$~Q1GQ3LO1SH0O3SH!xb9@F!sZ%H2O2SH3Q1GQFHO1SH4O3SH5!tx<4!tx'H6O2SH7!x?-H8!s\<N!s\+9O2SH:Q1GQ4WO1SH;O3SH<!s_8>0!sZ&=O2SH>!tq$?O1SH?O3SH@!zU<f!t;+AO2SHB!tq$wO1SHCO3SHD!tt<1!{9$!sd+EO2SHF!tE$RO1SHGO3SHH!sd<2Q38!sd-IO2SHJ!wR$NO1SHKO3SHL!sd8F!<N'%HMO2SHN!t~$DO1SHOO3SHP!{g3NO2SHQ!y9$!sL$RO3SHS!sL3PO2SHT!sL$!$@q31!:ed4!s%~!s%6FGO1!s$~!s$$SHUO1SHVO3SHW!v<3SO2SHXQ1G!$BY$HYO3SHZ!sI0nO2SH[!wS$iO1SH\O3SH]O2SH^O2SH_O2SH`O2SHaO2SHbO2SHcO2SHdO2SHeO2SHfO2SHgO2SHhO2SHiO2SHjO2SHkO2SHl!#D;%!#>D&?xO2!s6$?!9{h&!#4'&!#>J$!#8I$Gsf8Q?xQ4R!#~H$Q?xQ!-mI$2@!s/'n!s/&H6!s/'9!s/'=!s/&Gy!s/'a!s/']!s/'}!sS'2!sw'N!s/'P!s/'S!s/'Y!s/'^!s/'`!se'A!s/'E!s/'I!s/'MQ2aQ2kO!-S-C!s$'SHm!#;9%6SHnQ9?QGvQHk!va3z!va2M!v[/1QGuf8Q?z!v[-zQ!t#/o!t#$xQHj!t#3}!wb5!#7}%!t-,0QGwf8Q?}!t--}!t-0p!t-$|QHig03QhSHqQ1=Q!#8=$!#R4'3!#R4-Hrg03RFSHsQFTQGy!sp$1QG{f<QGyO1SHtQ4R!sl${O2SHuO6QG|!#K,&{!u&/G{!t{'QHuQ1@fA!sv$f0O6SHvi2w1!$Y\$wQ9?QH1QHhQ!tn&!,gP&HrQ!tV&}!tV&H0f<QG}O1SHw!tV&H0O2SHxO6QH1!tV&H0!tV/H0!tV,x!tV&}!tV'y!tQ-5QHg!tQ&!#:?$!tQ/H2!tQ'4f<QH!}{$z!tQ'4O2SH{O6QH5!tQ'4!tQ04!tQ,{!tQ%H2!tQ'|!tQ-8QHf!tQ'7!tQ46!tQ&1G!:WB'|Q1QQ=!<E8$H!v6$~f<QH6O1SI0!tm'~O2SI1!9~F'H7QH~O3SI!:/W&H~!t{/!#<O'!u$%SI3Q!:/;0QH}Q24Q5Xf|O8!uD&6!uD&I4!uD-<QHe!uD':!uD49!vo';f<QH9O1SI5!u$';O2SI6O6QH<!tr';!vo0;!vo+I6!tQ&9!tQ'7!tQ-@QHd!tQ'>!tQ4=!tQ'?f<QH=O1SI8!tQ'?O2SI9O6QH@!tQ'?!tQ0?!tQ,9!tQ&=!tQ':!tQ-DQHc!tQ'B!tQ4A!tQ'Cf<QHAO1SI;!tQ'CO2SI<O6QHD!tQ'C!tQ0C!tQ,<!tQ&A!tQ'=!tQ-HQHb!tQ'F!tQ4E!tQ'Gf<QHEO1SI>!tQ'GO2SI?O6QHH!tQ'G!tQ0G!tQ,?!tQ&E!tQ'@!tQ-LQHa!tQ'J!tQ4I!tQ'Kf<QHIO1SIA!tQ'KO2SIBO6QHL!tQ'K!tQ0K!zi,CQIB!tT&I!tT'D!tT-PQH`!tT'N!tT4M!tT'Of<QHMO1SIE!tT'OO2SIFO6QHP!tT'O!tT0O!v#,F!tQ&M!tQ'G!tQ-SQH_!tQ'Q!tQ3!#Pe%1QHRf<Q2NO1SIH!tQ'RO2SIIO6QHS!tQ'R!tQ0R!tQ,I!tQ%2N!tQ'J!tQ-WQH^!tQ'T!tQ4P!#3l+F!uz$Kf<Q2PO1SIL!tY&I!wZ$M!#3X+TQIKO3SIN!tg&I!wh1V!tg+!#]},IKQHV!sw$iQHU!#]}1IK!#]}'HVO!#]}-!uO&P!uO'O!uO-ZQH]!uO'X!uO4S!vz'Yf<Q2SO1SIP!vz'YO2SIQO6QHZ!vz'Y!u90Y!vz,Q!tQ&S!tQ'R!tQ&!tH&[!tH4n!tH'\f<Q2nO1SIS!tH'\O2SITO6QH]!tH'\!tH0\!tH,T!tH&n!tH'!$p/$w!$kl@O4Q!#T;$eQ9?QG`QGr!#<X&^!ty3G]!xl,?`O1SIVf<QG]O1SIW!xl'VO2SIX!xl+G^QIVO3SIY!xl'V!u7/G_!u7+!#9>164Q26Q5!%r?q!+y^A?f!+yHG!s+%!,-s+X!9Vf$!s7%!+yZ$VO!-8raHQ4L!-W~,IZ!%%n+!suV!,P2-4e!+y#+!szB7!,_^Z7P!,0/$I[!sg[gQ!9w/F!t--IZ!+vyq!yA81?Q1if0f1!-8I'!9t]$6of:O2QA!:1'%f6f!-~{-!s+A!$yv'!s+$!-8'D!+uX826Q64fb!+uG&1Jp+01_p+02]!9f1~O8!~H&IV!~+$e!#Gl%]!#45&!-Pv$wQ9?QGcQGq!#3e&b!#3e3a!#3e+24O1f<QGaO1SI]!#3b%!#ES&2SI^O6QGc!#M/&!s>%QI3QI^!t\&!s:'!#F/'eSI_!ti&a!ti'`!ti-eQGp!ti'd!#7K3Y!ti42YO1SIaQ!tY%e!tY6!t=&2Y!t='b!t=-hQGo!t='f!t=4!#eK$1QGgf<Q2^O1SIc!u{&GgO2SIdO6QGh!tC&Gg!#6Q/g!#8b+d!#7+&g!s=$!wb&2^O2SIef0O6!t`-kQGn!t`&1@f@Q5RQ2keSIfO2SIg!tq3If!v0,1JQ2l!'l&$SPSIhQ24Q?`O2!'te+4!/,t0Q=}O2SIiO1SIjf<QIfO1SIk!#99&jO2SIl!#99'IgQIjO3SIm!#99&j!uf0j!#99:IiQ=}Q5X!s]$iQ26!}w+!u%+Q!t|$f0!t{EnQ=}!t7&?SIo!sz'4QIo!#@6%=}O2Q26fLO!}@$T!u7&i!tV%O3e!#M#&2`O2SIp!wF-!xw&l!xw4@!xw'mf<Q2@O1SIq!xw'mO2SIrO6QGn!xw'm!v70m!xw,!$0v&Gm!s=$!xw'@!zY's!tW%!#>V/23f@!$TR;eQ2kQ2rf:f1g03Smf1QHmQ2pQ4Tf0O5O2i2x2H!'qh$!'it$1SIt!ug&!;MA$ki2y4__rc!s4$!'t%$hi2z4Hin!$]~$z!'rd$n211!wX$1012!wa&!sF$!/Rj$i!sLCi2{2H!,^H${!sxH3!sL'0!sL-124000i2|1e!u#$|i2}4Hso!+~C$}i2~3Hf!~A%~i303Hv!s3$30i315Hpin!w&$31i324Hsc0!s4$2i333Hs!uy$!<l5:!/7x->>Q!/6^:!+Ul$li342CZpB0134f0O1Q3YQ=uO1!s|$!/6kI>1O3SIu!/6k+!s7%v!/6k_IuQIvO7SIw!/6kb!-XS&!/0V'!-Hm'!-I#'!/-C,2qQ!/->2Ix!$gS'3SIyO3SIzO3SI{O3SI|Q!/,S1I{Q!/'+1Iz!#Elv!#?W9!#E~3!/&i4!/%b4!/%t=!/%i'?6Q!9w4-!/%'A!/$s;9!#G61!/%'&9!7RD$O4!#G0Cg03U>SI}!#GLU!/%@$9O2SI~!-Uo/O6!#EOY!#GmCoQI~!#Ge&!,>PF!,\C~CQ!-x/G!/$HC!/#,D!-}T[!-}#<=O6O7SJ0!tID!-{at>O6!vUE!th-!-xs8O!9Unlmi354__x!sX$3!,C%$!,CI5!#3/J!#KJ$!:Tp$g03UbSJ!<^F%Q1!%X1%f9!-y,$SJ2Q!,_y$9O2SJ3Q7!<`B$tQ1Jf5!,Rw%!,C|$4MO2f>!9UP0:!9W//;!sN$!sE+6!9W/2!-zP$!tQ+!tM$!+3Y$Jf:!+9Z+!sn&1_QAofC!-zy/!9pp$?!sw$Q1Jf?f>!-z4-J4fF!t0+4`f<O2f!+l$%24fA!-y`-1Jf=f>O2SJ5!-yi-?!+DU$J!'$]&!sT&J6!-u0'J5!-yip!#;,0!#Oq@!-yu335!#P1-!s+$!,uJ+!-z%'63!-aH-!-z/R?fH!-z3N!#b+$!#Pu$!-z3l?WeQ!-x~2IyQ!-o|-!#=m+!#=5yQ!#=/@!9pA4!-o4'7<!-o4%!/@,&J!#=R&!s/Y!--s4!,fC'Af!9py2!#]c&!#=v?!s+;??!:5v/8!s2-!/@M$f8!#^?$!,Xg,8!#>g+!sV-!#>HEQ!#>C9?h!#=fD!-oRD!#>0\!-p`'!-+cG!-pbf!/5T]JQ?HO3SJ!60r$\!%X~G6[Q5!9mpO!/B;_7MO3SJ9!tnT!/B,,!xZZ6bQ?KO7SJ:!uWw!uI%!:52I!wf&!uIef!#D3G!uhE!-DM,!}=;jO6SJ;!#AB~!/;3Z?mQ!#@q+?Q1if1f8O3QJ2QJ3!9pK/:f6!#@B/!/w6$7hQ!/9N$@!/:%+i!/:%/9!9p$-7jfC!s0&\!s0$7!#bW$if<Q24O3!t[+!#>Z~!#>ZB2!/9Q8!#>K;!9p+2!#>]%!-y%%H!9o~G!#zl$!#>;r3YQ?nO1e!s/$oO1!-xy3IxO4eQ!-xn-Q!-xi:I|O3O4SJ<eQJ<Q!-xd$!-xS'IxQ?uO3SJ=!-ww6J=O4SJ>eQJ>Q!-q<$!,3l$!,+s$F2QF1Q!%`g+!%?g%2!%_X92qQ!%_X0J?Q!%_3MQF8Q!%^~9!%^q4!%^i'!%^a'!%^V'!%^F'!%^1'!%^%'!%]yF!%]EB!%]5'!%\a'!%\Y'!%\Q'!%\I'!%\4'!%\+'!%[|9!%[t->0O1Q!%ZU[J@Q!%V6$FXQFZQ!%Fh$F`O9SJAQJ=Q4RQ!%EM3!s@$O4SJB!$$#$FcQ!%EH1!x9%!%E&/JB!%E&$Q!%A@<QFnQFoQFpQJAO1SJC!%@{7QFrQFsQJ!0'}%qO3SJDQ!%@P3!%=y0oQJA!%@K@QFx!tE&EO2!%=f%!$YH&F{!sA&FO!%@<HF}Q!u40JDQ!%?jC!to-!%?O8!tg-!%?O&!t_:!#c%8!%>~D!0#-$7SJGQ!%9uFG6!u\4!%9TC!u\/!%9T7!u\,!%9T'!u\4!tN'8QJC!%9A,JDQ!%9&C!tN/!%8g7!tN-8!tN9!v|:!%8>,JGQ!%35@G?QJC!%2z,JDQ!%2l@GA!u00!%2Y7!u0-A!u0;!t<+!%2B?GC!t<0!%1l7!t<-C!t<7!vD:F!vD1!%+=?JDQ!%'~@GI!tv0!%'k7!tv-I!tv9!sz2J!sz0!%'=7!sz-J!sz5!up:M!up1!$}fHGO!t\0!$}S4GP!t\/P!t\6!$oi$GVQGWQGYQ!$b;-G[Q9?Q!$b'+!$aU$!$`}$!$``-!#}8$>0O1SJHO3SJI!sB-iQHKO3SJJQGnO2SJKO2SJLO2SJMO2SJN!$_w$GtQHlQ!$OT-!$N_-!$Mc,!#xZ&z!#xZ/J@!$MF-QHtQ!$M4&HvpB!$:B'!$LW<J@!$LW-QHwQ!$LE&!$KmIJ@!$Km-QHzQ!$K[&!$K'IJ@!$K'+H~QI0QI1O6QI2Q!$INIJ@!$IN-QI5Q!$I<&!$HdIJ@!$Hd-QI8Q!$HR&!$GzIJ@!$Gz-QI;Q!$Gh&!$G8IJ@!$G8-QI>Q!$F~&!$FNIJ@!$FN-QIAQ!$F<&!$EaIJ@!$Ea-QIEQ!$EO&!$DwIJ@!$Dw-QIHQ!$De&!$D5IJ@!$D5+IKQILQIMO6QINQ!$BMIJ@!$BM-QIPQ!$B;&!$Ac@J@!$Ac-QISQ!$AQ&!$@yYJN!|z'^!|z4!$@y&IVQIWQIXO6QIYQ!$4{1JM!sg'b!sg4!$4{1QI]!$31%cQ!$3~1JL!sl'd!uf4!$3~1Q!$3w,!$3U-JIQJK!sl'f!sl4!$3U&JHQ!$3N'JHO2SJOO6QJI!$,U%JHQ!$,U,JH!$,U'JO!#6'%JH!s=$eQ!$3D2JJ!$3D+!$331J@!$33+IjQIkQIlO6Q!$2+-IC!$1q53N!$1q8InQ3N!$1@&g03V?Q2l!$1~$Q26O2SJPQ4S!#VX&_!#HH%Ih!$+B$Q4SO3Q2{!%aw%JQ!#=6$QDb!sO,!%f_$4!0DF'SJRQJQ!sF,3!<W''!sF%g03V[!t,%!%fK8!tz$!+z\%!tg&J!#UD$!>49$Qf0!u4%!#ins!v[$!&H3SJ;!#]bC!,>I,t!#\&I!-]e'!$Ay$!#Y^0Q1_Q6!<Z|$As!#Y/9Ff0!#XK$f[f!$OY&!#WPqO!-^i$kO4!x]&4SQJPO3g03W;!&5~&lQ!$9;0f0!$93@!zn,@!$8y%3NO2QJP!|R+k!$9#33N!$9#$!$8uDJ@!$8u-QIqQ!$8c&!$7|M!#MP%eQ!$7J2!s+$!$7B%!s+$!$7:i!s+$!$74c!tl$!#@M$}!s+$~pB213!$6Z$1!s+$2p!$6YIIw!$6YBp!$6S'n10212@12101021112|1!}~$2!1Xl%!#>L$!0]SJV!%/b1!:#lA7!9je&7x!s/'!9j\&8!0DQ&85!s/'8!s/'<!s/'@!s/'C!s/'G!s/'J!s/'M!s/'P!%RibX!%IH8!w0<212li364BRfr!x&$6i374HT2!$<=$7i384HT2a!s4$8i392E!x^%9i3:2V!s2%:i3;2R!s2%;i3<3P2'!s3$<i3=3U!#4L$3=i3>3U!#4_$3>i3?3U!;?~$3?i3@3U!;@E$3@i3A3U!;@d$3Ai3B3U!;A'$3Bi3C3U!;j?$3Ci3D3U!;j^$3Di3E3U!;j}$3Ei3F3U!;kD$3Fi3G2U!s?%Gi3H2U!s>%Hi3I2U!sq%Ii3J2MF!s2$Ji3K3_H1!z<$Ki3L3_H!|,$3L!|#+0!|M9i3M3Hmf!sS$M!|T7!sS1N3HF!sS%N!sSEO2_H!sR$O!sR?2!sR$P6USTRM!u^%Pi3Q!s6%!ub%Qi3R5UWIN!s5%Ri3S4UPB!s4%Si3T3US!s3%Ti3U3US!sm%Ui3V5Htt!xF&Vi3W3HfP!ta$Wi3X3HfS!s3$X!vDC!vw%!uhC!w82!sL?!v0>i3Y4Hcf!u&%Yi3Z4Hmc!s4%Zi3[4Htt!s4%[i3\4Hsp!s4%\i3]3BLd!s3$!#:U$k!s2%i3^3BL!$Dn$^i3_3TDl!s3$_i3`3Cpb!t`$`i3a5C594!yO%a!yOEb5C5936!sU$b!x|Ec3C1!sS%c!sSEd3C!tW&d!vH?e1!~B%ei3f3_H2!sX$fi3g2M!xU%g!t9Eh2M!xt%h!x$H!xt~!xt/!tl'i3Har!sS$i!syH!#;P'!#;v6213e!tG%i3j2HD!s2$j!tSEk4HPB'!sT$k!sTEl3HS!sS%l!x&?m3HL!zy%mi3n3Hpd!sZ$ni3o3Hb!zS%o!zDEp3Hbv!sS$p!sS=i3q4HBI!t=%qi3r5Plens!s]$ri3s4Plen!s4$s!t@Et3Pd!#>#$t!sSEu3Pfc!sS$u!sSEv5Pb!$R7%3v!uD?w3HP!uC%wi3x2HB!s2$xi3y3HPu!sf$yi3z2P!#8a$zi3{2P!|+%{i3|3P1!s3%|i3}3P1!sL%}i3~3P1!},%~i404reg!vB$40o").
Qed.
End Walk.
End FXG.
