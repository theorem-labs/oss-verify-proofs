(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p CompressBlk6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_SendTree6_1p () := KReplay.lz_vm "#$k3C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3D6P<SendTree6_1p3FXG4Walk5GREGS!tf25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wE>Z!vx?1Z02!s~>t!u]vK!u]<2eq00C8!t@T8PropExec4getrK!xkD!v--!tL-4True01C9!tNT2E1:SymEx2Expr2zw!vp<3add!uq:x00I!uqU6CatSim6msteps00C:!wvY2DP5DPImg5psegs!wK`mkst!tV[3D6P6Segs6p7s6p_rom!}`<4bool!{}>3eqb!z~vHREGSC!tc;3fs!|Cv6cntsnz!tD=snd!zwY9!zw%Tac6reg_in!vPvCLOBIK!x5A2!yHV8ZlibSpec6zmodel9TreeModel4toff!y/=sub!vLY7BitsLib3BRH!shY8DSLayout8dsl_SIZE!tu=pow!t3b=p_pending_buf!#4$8or00!t5Y6MemRel;sub_franges!uC=mul!xQp5tsize!t><8eqb_spec!#3E;7reflect!#>J=4prod00K!sFA1C!vv78eq_ind_r!sd,5Lists7ListDef6Forall02I!wCY!}o%8sidecond!x3\!sn'c_denot!#3Mb3mkE!#4V<app!vl=list!#Ch-!sF81!#5>cNoVals!#5>t3stF!v\dF0'K!x~i1!#6pA1K!#IU?5Instr;branch_!sx&!#ARb4expr03!snj!yA=3nat!sEC!uDk!#D`eed!#3'B1!~;`9scs!~<i=!t^%_of_rev!#Gn73and01!#9b7!#H1$0!tSc7pins_okI!x/i0C!wC:3nth!#9W;>pow_pos_nonneg!sN<:pow!sJ&I4!sJ&9micromega:ZM!s1';!s_%!u>$!#:2>list00K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!#4u$!t|D5!sJF4K!uHL!tA77EnvRing5PE!~S$!stD3Op203!spE!#;6=!v>$!uvG3!sj<!#Wt&2!wk<8B!sl&C!z\@CZ!sT$Checker_sound!~]82eq01!srA=!sr0C!zj<4find!v`E!w'F7!wuI5!~h,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#F0<;le_preorder!|B<:comparison!#En=!sL/2K!wR@!#3|/2!vED5Psatz06!sOK!tLO!{P7!#4d+3!sD@1!t_K5!sOK7!ylE5!ylI!#3UE4!#?&dvv!#<Eb8vb_goalsI!#An?0!#O,e;LmatchModel8pb_range!s~f<DeflateState7tree_dl!s~s=ds_bl_!t+$fc!t+~_dl!y-d3vf!#MHc8f!y/&!sodrg!yx&!#FL^6region!#Dvd;symex!#:j$!#OuwC!#O1_9sym_state!#Krk8!snj=!snj<!snj4!ygasentry00I!wuj!#Z%`3run!{Ad!uH$!t]%!#Z+;6length!#u?=N00C!#p]?;bv_unsigned!sPA5bv_eq!v7`7regs_ok!sk`6s_reg!#4yc7change!#k<c7sr_pins!uJ`5sr_id!v5ainv!vyc4s_pc!sh`9mem!#WO^!v-+_log!zNA4BvWf!#L09x!#fR=tra!wtb6sr_get!#J#;4lxor!#jg<ltbC3!uP%7tactics<f_equal_help!#j1@reflC;!u4T!#;2<9lxor_ltb!#^Fd6szwrap!|ac:!#tw$_sub!x483not!#S[E7!#]Y75False!#[z-!sC-6eq_sym!wH<7eqb_neq!#KJJ4!#JX=3P!#fB$!#7b;Z03!ts<i!#A#v4PURE!x'Y!#vV&2BR!#s'fSend!#xV$BINVI!#Jvwid!#Lxg6ZIface3arr!#Lnx!#Khg!tt&7arr_len!txs>ds!#zF-!#xvo9!u|$len!#rPu2CI!v%s3Le!$&avcnts!$9jvFRAM!~RZ!#~|%6mapped!vfs;ds_bi_vali!t&t9!t&%!zhi!t$0:!{o,!#6G`6BR_ou!#A|Y!$+m';dsl_scalars!sqb:dsl_array!spc9dsl!vC$A!z6`9!s7$!vC]!w0'8BR_cel!#XkZ!t\&4cell!sh`5!tS%!#8:pge!v<[TreeMem9!xa%!#]`[!sn3fcK!#=dz3!vZV!#5u':TreesApi6p:call_frame!$A=^9u64!#dF[!tf+?CompressBlk6_1p8pb_smal!#dCf!#fC-2pb!#BEr=d!s3%!#YJ`!}]';BR_st_other!$QN:?!s<26BvBase=Z_to_le_bytes!#JXE6!#Iw;6of_nat!y-V7CatExecD!#ZR$_!tb0!v9a@!$<n,_mono!tm^6w!t_%!#BItGI!#5u_>!s7$_out_refl!#OB+!$0>8!$@``@cell_write!z0&!#SxnB!t+-same_at!t|`=!#B`$_!x%%!$7|S3!$9fi!sna!#m'&1!t\j5!#hhi>!#7dn9pb_read4m!#9P^3rdn!$+_C1!#5{R!yS$_le_to_Z!zNY!#dD,!#s/%C!x;_7flat!#gUdok_ok!v+K>!|4$!sE+8store!tR\!v/,>!#tY%!su'!#9{4;Zify!$,{+w_iff_rev!#]\2Peano2le!$6v7!sk/5mkrel!#:i24Znat5Nat2Z6inj_le!smB7!tZ&!sMB9and_morph!#eP8!uD%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v@Eap!#eF<6to_nat!#5,`!#tI%1!t4=ltb_lt".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma tree_dl_set_bi_buf : forall s j t', tree_dl (set_bi_buf s j) t' = tree_dl s t'.
Proof. intros s j [| |]; reflexivity. Qed.
Lemma tree_fc_set_bi_buf : forall s j t', tree_fc (set_bi_buf s j) t' = tree_fc s t'.
Proof. intros s j [| |]; reflexivity. Qed.

Lemma mod16_congr : forall a b, a = b -> a mod 2 ^ 16 = b mod 2 ^ 16.
Proof using . intros a b ->. reflexivity. Qed.
(* [comment removed for export] *)
Lemma mod16_up : forall a b, a = b + 65536 -> a mod 2 ^ 16 = b mod 2 ^ 16.
Proof using . intros a b ->. change 65536 with (1 * 2 ^ 16). rewrite Z.mod_add by lia. reflexivity. Qed.
Lemma wrap16_id' : forall v x, v = x -> 0 <= x < 2 ^ 16 -> v = wrap16 x.
Proof using . intros v x -> Hx. symmetry. apply wrap16_id. exact Hx. Qed.
Lemma land16_mod : forall a, Z.land a 65535 = a mod 2 ^ 16.
Proof using . intros a. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.
Lemma land16_range : forall a, 0 <= Z.land a 65535 < 2 ^ 16.
Proof using . intros a. rewrite land16_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma land16_wrap16 : forall a v, a mod 2 ^ 16 = v mod 2 ^ 16 -> Z.land a 65535 = wrap16 v.
Proof using . intros a v E. rewrite land16_mod, wrap16_mod'. exact E. Qed.

Lemma zaluw_u64 : forall op a b, 0 <= zaluw op a b < 2 ^ 64.
Proof using . intros. unfold zaluw. apply u64_range. Qed.

Lemma cell_write_same_at : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell DPImg.psegs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w v -> Ha Hw. apply cell_write_same; assumption. Qed.

(* [comment removed for export] *)
Lemma lxor_eqb : forall a b, (Z.lxor a b =? 0) = (a =? b).
Proof using .
  intros a b. destruct (Z.eqb_spec a b) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.eqb_neq. intros E. apply NE. apply Z.lxor_eq_0_iff. exact E.
Qed.

(* [comment removed for export] *)
Lemma lxor_ltb1 : forall a b, 0 <= a -> 0 <= b -> (Z.lxor a b <? 1) = (a =? b).
Proof using .
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)).
    assert (Z.lxor a b <> 0) by (intros E; apply NE; apply Z.lxor_eq_0_iff; exact E). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record STH (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (mc : Z) : Prop := {
  sth_ret : ret_ok ra;
  sth_L : BRH F S p PBL;
  sth_fr : call_frame F mem S (p_pending_buf p) PBL sp 80;
  sth_br : BR6p F mem0 S p PBL mem ds;
  sth_t : t = TL \/ t = TD;
  sth_mc : 0 <= mc /\ mc + 1 < tsize t;
  sth_len : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15;
  sth_dl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536;
  sth_bc : forall c, 0 <= c < 39 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 65536;
  sth_bl : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16;
  sth_binv : BINV PBL ds;
  sth_pbl : 0 < PBL }.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 80).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).
(* [comment removed for export] *)
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STH F mem0 mem S p PBL ds ra sp t mc.

Let Hret : ret_ok ra := sth_ret _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := sth_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hfr80 : call_frame F mem S PB PBL sp 80 := sth_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := sth_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sth_t _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := sth_mc _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := sth_len _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 := sth_dl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 39 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 65536 := sth_bc _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 := sth_bl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := sth_binv _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := sth_pbl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 80 <= sp <= 2 ^ 63 := proj1 Hfr80.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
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
Proof using .
  intros s v l (P1 & P2 & P3 & P4 & P5) Hl Hr. unfold PURE.
  split; [apply send_bits_BINV; assumption|].
  split; [intros t'; rewrite sb_tree_fc; apply P2|]. split; [intros t'; rewrite sb_tree_dl; apply P3|].
  split; [rewrite sb_pbl; exact P4 | apply sb_lens; exact P5].
Qed.

Lemma PURE_Len : forall s i, PURE s -> Len s t i = L i.
Proof using . intros s i (_ & _ & P3 & _). unfold Len. rewrite P3. reflexivity. Qed.
Lemma PURE_blc : forall s c, PURE s -> blc s c = (BC c, BL c).
Proof using . intros s c (_ & P2 & P3 & _). unfold blc, Code, Len. rewrite P2, P3. reflexivity. Qed.

(* [comment removed for export] *)
Definition RBr (r : reg) (R : bvmap 5 word) (s : deflate_state) : Prop :=
  (bv_unsigned (getr R r)) mod 2 ^ 16 = ds_bi_buf s.

(* [comment removed for export] *)
Definition KREGS (R : bvmap 5 word) : Prop :=
  getr R 10 = zw S /\ getr R 11 = zw T /\ getr R 12 = zw (mc + 1) /\ getr R 13 = zw (S + 2047)
  /\ getr R 16 = zw (S + 5936) /\ getr R 17 = zw 65535 /\ getr R 5 = zw (S + 2748)
  /\ getr R 6 = zw 16 /\ getr R 7 = zw 4 /\ getr R 28 = zw 9 /\ getr R 29 = zw 14
  /\ getr R 30 = zw 10 /\ getr R 31 = zw 15 /\ getr R 2 = zw SP.

(* [comment removed for export] *)
Definition HREGS (R : bvmap 5 word) (n pl c k mx mn : Z) : Prop :=
  KREGS R /\ getr R 14 = zw c /\ getr R 15 = zw n /\ getr R 9 = zw k
  /\ getr R 19 = zw mx /\ getr R 20 = zw mn /\ getr R 21 = zw pl.

(* [comment removed for export] *)
Definition DREGS (R : bvmap 5 word) (n pl c nl k mx mn : Z) : Prop :=
  KREGS R /\ getr R 8 = zw c /\ getr R 15 = zw (n + 1) /\ getr R 14 = zw nl
  /\ getr R 18 = zw (k + 1) /\ getr R 9 = zw k
  /\ getr R 19 = zw mx /\ getr R 20 = zw mn /\ getr R 21 = zw pl.

(* [comment removed for export] *)
Definition GREGS (R : bvmap 5 word) (n c nl : Z) : Prop :=
  KREGS R /\ getr R 8 = zw c /\ getr R 15 = zw (n + 1) /\ getr R 14 = zw nl /\ getr R 18 = zw 0.

Definition TGT (nl : Z) : word := if nl =? 0 then ((waddr! (AddrP.f_send_tree + 0x538)) : word) else ((waddr! (AddrP.f_send_tree + 0x164)) : word).

(* [comment removed for export] *)
Definition CLOBI : list reg := [5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 28; 29; 30; 31]%bv.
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

Definition stC : cfg := CFG [(0%nat, 65536); (1%nat, 65536); (2%nat, 65536)] [] [EVar 1%nat]
  [(addr! (AddrP.f_send_tree + 0xa0)); (addr! (AddrP.f_send_tree + 0xc0)); (addr! (AddrP.f_send_tree + 0x12c)); (addr! (AddrP.f_send_tree + 0x15c)); (addr! (AddrP.f_send_tree + 0x338)); (addr! (AddrP.f_send_tree + 0x164)); (addr! (AddrP.f_send_tree + 0x538)); (addr! (AddrP.f_send_tree + 0x544));
   (addr! (AddrP.f_send_tree + 0x3b4)); (addr! (AddrP.f_send_tree + 0x3e8)); (addr! (AddrP.f_send_tree + 0x20c)); (addr! (AddrP.f_send_tree + 0x460)); (addr! (AddrP.f_send_tree + 0x314)); (addr! (AddrP.f_send_tree + 0x4d8))] [].

Definition KP : list (Z * expr) :=
  [(10, EVar 32); (11, EVar 36); (12, EAdd (EVar 37) (ELit 1)); (13, EAdd (EVar 32) (ELit 2047));
   (16, EAdd (EVar 32) (ELit 5936)); (17, ELit 65535); (5, EAdd (EVar 32) (ELit 2748));
   (6, ELit 16); (7, ELit 4); (28, ELit 9); (29, ELit 14); (30, ELit 10); (31, ELit 15); (2, EVar 45)].

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 17); (36%nat, 2 ^ 63); (37%nat, 600); (38%nat, 600);
   (39%nat, 16); (40%nat, 65536); (41%nat, 200); (42%nat, 65536); (43%nat, 200); (44%nat, 10); (45%nat, 2 ^ 63);
   (46%nat, 200); (47%nat, 65536); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64); (54%nat, 2 ^ 64);
   (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64)].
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
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; st_read
            | zcond_close
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

Local Ltac run_with vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals stF F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds pins pv := run_with VB fuel dirs rds pins pv.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_dbg DPImg.psegs stC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6p_rom)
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
  pose proof (arrays_dl DPImg.psegs _ _ _ t Har) as TDl; pose proof (arrays_fc DPImg.psegs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl DPImg.psegs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  (* [comment removed for export] *)
  rewrite ?tree_dl_set_bi_buf in TDl; rewrite ?tree_fc_set_bi_buf in BLc; rewrite ?tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc'.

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
  | first [reflexivity | vnorm; apply srl_eq'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'; [vrange | vwrap | lia].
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

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K2).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac hregs H := destruct H as (HK & P14 & P15 & P9 & P19 & P20 & P21).

Definition HP (plp : list (Z * expr)) : list (Z * expr) :=
  KP ++ [(14, EVar 39); (15, EVar 38); (9, EVar 41); (19, EVar 43); (20, EVar 44)] ++ plp.

(* [comment removed for export] *)
Lemma h_emit : forall regs m0 m s n pl c k mx mn,
  CI m0 m s -> HREGS regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  (mx <= k + 1 \/ c <> L (n + 1)) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xa0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_send_tree + 0xc0)) : word) m s6p_rom)
    /\ DREGS R n pl c (L (n + 1)) k mx mn
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL Hdl Hmc Hsp.
  intros regs m0 m s n pl c k mx mn (HB & HPu & HAG) HRg Hn Hc Hk Hmx Hmn Hcase.
  open_br HB HPu. hregs HRg. kd HK.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl ds t) (n + 1) = L (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  destruct (Z_le_gt_dec mx (k + 1)) as [C1|C1].
  - run 40%nat [true] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0].
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold DREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run 40%nat [false; false] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0].
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold DREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma h_cont : forall regs m0 m s n pl c k mx mn,
  CI m0 m s -> HREGS regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  k + 1 < mx -> c = L (n + 1) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xa0)) : word) m s6p_rom)
           (mkst R (if n + 1 =? mc + 1 then ((waddr! (AddrP.f_send_tree + 0x544)) : word) else ((waddr! (AddrP.f_send_tree + 0xa0)) : word)) m s6p_rom)
    /\ HREGS R (n + 1) pl c (k + 1) mx mn
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL Hdl Hmc Hsp.
  intros regs m0 m s n pl c k mx mn (HB & HPu & HAG) HRg Hn Hc Hk Hmx Hmn C1 Ec.
  open_br HB HPu. hregs HRg. kd HK.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl ds t) (n + 1) = L (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - run 40%nat [false; true; true] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0].
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold HREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run 40%nat [false; true; false] [RVal (EApp1 0 (EAdd (EVar 38) (ELit 1)))] (HP [])
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; c; 0; k; 0; mx; mn; SP; 0; 0].
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr].
    unfold HREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac gregs H := destruct H as (HK & P8 & P15 & P14 & P18).

Definition GP : list (Z * expr) := KP ++ [(8, EVar 39); (15, EAdd (EVar 38) (ELit 1)); (14, EVar 40); (18, ELit 0)].

(* [comment removed for export] *)
Definition cntsnz (c nl : Z) : Z * Z := if c =? nl then (6, 3) else (7, 4).

Lemma tnz_blk : forall regs m n c nl,
  GREGS regs n c nl -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 < nl < 65536 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x164)) : word) m s6p_rom)
           (mkst R (if n + 1 =? mc + 1 then ((waddr! (AddrP.f_send_tree + 0x544)) : word) else ((waddr! (AddrP.f_send_tree + 0xa0)) : word)) m s6p_rom)
    /\ HREGS R (n + 1) c nl 0 (fst (cntsnz c nl)) (snd (cntsnz c nl))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_SendTree6_1p ()) [] "#/5up%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1!td%3nS1@Q!s%$g004Lf4f2f1f0O4g005dS1Ag006?S1Bg006[S1Cf3O2S1DQ1Bf3p,2mcO2O2Q1AQ!s:&g0079S1EQ11!s%'!u%&FO1S1GO1S1H!sZ&g007WS1IQ!s}%Q1If3Q1E!um7!s%/;!u;%!s$1S1JO1S1K!t%,83S1Lf8O1!s5%9KS1M!v1%9eS1Nf8g00:fS1OQ15!tD$!vm$Pg00;IS1QO3S1RO2g00;eS1Sf5O1O3!u_$MQ1=Q1Nf8Q!sb&HQ!sU%TO2Q1Sg00<iS1Uf6!s|$3O1O2!sb=!ud%!v:$VO1S1W!sr&X!sr$f4!s`%!s]:1Q!xw%YO1S1ZO1S1[!se&\!se$Q1CO1O3O2O2!u@$=FS1]Q1>!s%$Ag00=`S1^g00>cS1_g00?jS1`p,2fxf:!t9$<!wV-1!s/-1!wY1!s5/!{,$aO1S1bO1S1cO1S1d!wy7!w}%e!u$&ff9g00@kS1gO5Q!tT'0g00B6S1h!x$%BVS1iQ1Uf8!vz,S1jQ1U!zJ$!s;/kO2!u8=!s25!tp>l!tp&m!sv4!ss21!s%-2Q!up%n!s~=o!s~&pn010!s#$20000f9Q1gO5!yG$g00C3S1qf0Q1jf7f6Q1Cg00DKS1r!}m+DhS1sf7f6O2S1tO3g00FAS1u!sG%Q1tO3O7!~`$5O1S1v!ye$hg00F^S1w!w%$GeS1x!y9$I=S1yO3S1z!z4,2f!vp${Q1Nf<f1O2O3!#3H$i201rpB1120O2O2i211RpB0121O2f3Q1Lf:!}5$!sq,;Q1R!{@%8!{z4;Q!|P&Q1Uf9!|K>;Q!|,'7!|,1;Q!{_7!sb0<!tO+9!s~4<!tO/:!tO><!tO+8!tO1<!tO6Q!}%-Q1^Q1_!{D+>Q1ff=Q!{X1Q!{S$Q!{N%<!{9/|Q!{<%mQ!yJ4=!yJ,Q!yE%|f;f:Q1CQ!y@'Q1sf;f:O2S1}O3Q!y6,}!y6%vQ!xb,!xY$@!xY/!xT,!xO+0!un,>!vt+;!vK4?!vt/=!vt>?!vt+;!vt1?!vt8!s`-@!t1$S1~!t4&>!t4>@!t4$S20Q1Sf<!t71@!t74!x'>BQ1ffA!x'?@!x'-21!x'=A!x'321f?f>!x'3?f>O2S22!x'/22!x':D!x'MB!wg+21!vM4C!w[+?!vJ1C!vJ6!s^-D!s^+@!s^1D!s^2!w$>FQ1ffE!w$?D!w$/3!w$=E!w$43fCfB!w$3CfBO2S24!w$04!w$:H!w$MF!v'+B!v'1G!v'4!va-H!#>',aO1S25!#9#$26!sY$p,1S!sZ@1!#<z$27O1S28!sb&9!t=&Up,1Sg00I]S2:p,1t!vb%;O1S2<!s{>!#;6'!#C\$2=O1S2>O1S2?!t0&@!t0&kO1S2A!tn@!sd%BO1S2C!sd&D!tn/!u='!s%5GO1S2EO1S2F!#<A,2!s=$HO2O1S2I!tI>9O1S2J!tA&K!tA4!#=q1!#A/,27!t7%L!tB,M!s1,NO2S2OO1S2P!w^A8O1S2QO1S2R!tS&S!tS&!ug42GO!#>t-2TO1S2U!t,>!xb$V!s}&W!uR:!#@911!yx&X!t:/!t>%Y!vl%Z!t@=!x4%!#EP%2!{6&2JO1S2]!tv>FO1S2^!s\&_!uu,!zm$`O1S2a!zFAV!to%b!si&c!si,YO1S2dO1S2e!wNA!si&f!si&g!si&WO1S2h!tLA!w]$S2i!sa&j!um&5O1S2k!vK>!zs$!#E%%2m!t?&HO1S2n!~x/!t<2!||&!#Da%2p!s^$g00JoS2qp,2sp!sP$nO1S2rO2S2sO1S2t!#A9&!s$5!#6u=JQ1ffI!#6u>H!t;$!#6u%u!#6u<I!#6u3ufGfF!#6u2GfFO2S2vO!#6u-v!#6u9L!#6uA=!vb,JQ!#6%>KQ29O2Q!#5D3KQ2@O2Q!#4i3KQ2DO2Q!#3^3KQ2KO2Q!~Q4KQ!~3$!}b4KQ!}L$!|`4KQ!|J$!|B4KQ!|+$!{t4KQ!{Y$!{I4KQ!{-$!z~4KQ!zc$!z[4KQ!zE$!z=1KQ!yz$!yXA!sk-L!vk:L!vk:L!vk:L!vk:L!vk:L!vk:L!vk:L!vk:L!vk:L!vk:L!vk:L!vk7L!vkC!}C>NQ1ffM!}C?L!}C/w!}C=M!}C4wfKfJ!}C3KfJO2S2xO!}C/x!}C:P!#A:LN!y8:O!y8:O!y8:O!y8:O!y8:O!y8:O!y8:O!y8:O!y8:O!y8:O!y8:O!y87O!y8E!si-P!vQ:P!vQ:P!vQ:P!vQ:P!vQ:P!vQ:P!vQ:P!vQ:P!vQ:P!vQ:P!vQ7P!vQA!|a>RQ1ffQ!|a?P!|a/y!|a=Q!|a4yfOfN!|a3OfNO2S2zO!|a/z!|a:T!|aMR!xv:S!xv:S!xv:S!xv:S!xv:S!xv:S!xv:S!xv:S!xv:S!xv:S!xv7S!xvC!sg-T!v7:T!v7:T!v7:T!v7:T!v7:T!v7:T!v7:T!v7:T!v7:T!v77T!v7?!|,>VQ1ffU!|,?T!|,/{!|,=U!|,4{fSfR!|,3SfRO2S2|O!|,/|!|,:X!|,MV!x\:W!x\:W!x\:W!x\:W!x\:W!x\:W!x\:W!x\:W!x\:W!x\7W!x\A!se-X!uu:X!uu:X!uu:X!uu:X!uu:X!uu:X!uu:X!uu:X!uu7X!uu=!{Q>ZQ1ffY!{Q?X!{Q/}!{Q=Y!{Q4}fWfV!{Q3WfVO2S2~O!{Q/~!{Q:\!{QMZ!xB:[!xB:[!xB:[!xB:[!xB:[!xB:[!xB:[!xB:[!xB7[!xB?!sc-\!u[:\!u[:\!u[:\!u[:\!u[:\!u[:\!u[:\!u[7\!u[;!zu>^Q1ff]!zu?\!zu-30!zu=]!zu330f[fZ!zu3[fZO2S31O!zu-31!zu:`!zuM^!x$:_!x$:_!x$:_!x$:_!x$:_!x$:_!x$:_!x$7_!x$=!sa-`!uA:`!uA:`!uA:`!uA:`!uA:`!uA:`!uA7`!uA9!zA>bQ1ffa!zA?`!zA/2!zA=a!zA42f_f^!zA3_f^O2S33O!zA/3!zA:d!zAMb!wf:c!wf:c!wf:c!wf:c!wf:c!wf:c!wf7c!wf;!s_-d!u#:d!u#:d!u#:d!u#:d!u#:d!u#7d!u#7!ye>fQ1ffe!ye?d!ye/4!ye=e!ye44fcfb!ye3cfbO2S35!ye05!ye:h!yeMf!wL:g!wL:g!wL:g!wL:g!wL:g!wL7g!wL9!s]-h!te:h!te:h!te:h!te:h!te7h!te5!y1>jQ1ffi!y1?h!y1/6!y1=i!y146fgff!y13gffO2S37!y107!y1:l!y1Mj!w2:k!w2:k!w2:k!w2:k!w27k!w27!s[-l!tK:l!tK:l!tK:l!tK7l!tK3!xU>nQ1ffm!xU?l!xU/8!xU=m!xU48fkfj!xU3kfjO2S39!xU09!xU:p!xUMn!vp:o!vp:o!vp:o!vp7o!vp5!sY-p!t1:p!t1:p!t17p!t11!wy>rQ1ffq!wy?p!wy/:!wy=q!wy4:fofn!wy3ofnO2S3;!wy0;!wy:t!wyMr!vV:s!vV:s!vV7s!vV3!sW-t!so:t!so7t!so/!wE>vQ1ffu!wE?t!wE/<!wE=u!wE4<fsfr!wE3sfrO2S3=!wE0=!wE:x!wEMv!v<:w!v<7w!v<1!sU-x!sU7x!sU,!vi>zQ1ffy!vi?x!vi/>!vi=y!vi4>fwfv!vi3wfvO2S3?!vi0?!vi:|!viMz!uz7{!uz,p,3HLbg00KLp,1Fp,1Sp,1pp,3PBLO4!u+$AQ1BQ1Cp,1SO2S3@!s5$!$2M&LNO2S3Ag00MVQ2oQ1EQ2FO1S3BO2S3CO2O2S3D!sn/g00N3S3Ep,1pO1O2!su%Q!s7'!tI&2S3FQ!sf%!$F5$O!tF$3AQ!s`13!u&$!sM-ZS3Gp,1F!$-a-c!sT%!#X[%!sF&2OQ2o!s80!$/;5!$1C+O2Q2`O3!sR'!t}2!#B-,S3H!yp=p+01@Q1ff~!ys?}!ys/I!ys=~!ys4If|f{!ys3|f{O2S3J!ys0J!ys9p+01B!yvD3DQ3Hp,3Hsp!xF&2rp,2spO2S3KQ1B!$,X$3CO2S3LO2p,3Htt!xq'!$MU02B!$2|,3MQ!$94,3N!sY'U!s=+g00PcS3OQ2`g00Q@S3P!sV'O2!t&-2!$4<02!$6h%!s$1S3QO2S3R!th-3O1Q!sy,S3S!y|$!s7&!sH$!$NZ02Q!sw1T!xr%UO2S3V!up%mc!|S-2mcO2S3WQ1IQ1k!t90XO2g00RSS3Y!wM$p+01A!s:$S5S3Z!wm$@!s@-3Q1i!sO/O2!s7&C!s<$O2Q1hQ!s^/D!sC$!#5P>p+01JQ1fp+01!$1h>p+01!$1k-3[!zd$S3\!zg7!st,!zj/[p+01Gp+01!$1w1hg00SXS3]!s7%O2f2g00T8S3^!sI&2[!wP'!$4v$3_O4S3`Q!sG,^Q2`O4S3a!tX1S3b!{l0b!{l=!$2vB1!vv,E!v{$O3S3cQ3Y!v=&G!v=/d!v=&e!wV+Q!s:%3Q1i!s1&!yN$fQ3\!w}/!ss&I!ss,!s\$S3g!x3AN!x3&!$'k$S3h!x63f2!wp;!$+F&S3i!ws+!tT%!$,0-3jp+01K!yG&!x,-3`!w$0`!w$=!$+[5S3!vE$l!w-5!tQ&J!v#4mg00TXS3n!wS&I!sS$!#;2%!v%&!$PZ%0O1O3S3o!}E+f!u@$pQ1Bf1Q!$a}$S3q!vxAQ!vx&P!vx&r!vx/m!s@,!{Q-!u1%O!v\/sf3!w2&CQ2[Q3_!vC;S!zE7S3t!v@,i222Hc!sA$2i232P8!s2$3i241c!sK$4!v-0M!v-'!vL$!v1%u!#4P++01JO2Q!#3\$J!v4+vg00U6S3wg00UWS3xg00V_S3yQ1_!w+$g00WeS3z!ua$g00XiS3{!$\?$YFS3|Q1@p,1SQ!s0$Q1C!s/<2;!s/%!$_h$!s1%!u,$!s1+K!s14!sv?!t#,s!sA5g00YfS3}Q1@O1O3!s$/S3~O3S40!s<1O3g00ZFS41!s0$[MS42g00\cS43O4S44O3S45g00]gS46g00^oS47g00_OS48g00`AS49g00aIS4:g00bQS4;Q!s%~!s%6g00c0S4<O1O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1g00cOS4b!|e+1S4cO2S4dQ49Q4:Q4`O1Q!s9%eO4S4fQ3}Q3xO1f2!#3Z$g00dWS4gQ44Q4dO2Q!s1&eO2O3S4heQ!{E,!s?$fO4eg00e[S4iQ3xQ45O2S4jO6g00f<S4k!sT/3|!sI$!tD+O3S4lO4S4meQ4mg00gCS4nQ3x!t4,OQ!|N%PQ!|I$Q!|DeN!s1,L!s10!{B$o!{B3Q41O3Q42Q!{3%pO3S4qQ4lf0O4Q!uU+OQ4pQ!uB%reQ4rg00hQS4s!#3m/QQ26O2S4t!$GV9!sJ&9O2S4uQ2<O3S4v!sG6@O2S4wQ2AO3S4x!sG6DO2S4yQ2IO3S4z!sG6KO2S4{Q2PO3S4|!sG6SO2S4}Q2UO3S4~!sG6WO2S50Q2ZO3S51!sG6\O2S5!#fe$S5!u]7_O2S54Q2aO3S55!sG6cO2S56Q2eO3S57!sG6gO2S58Q2hO3S59!sG6jO2S5:Q2kO3S5;!sG6mO2S5<Q2nO3S5=!sG6pO2S5>Q2tO3S5?!sG51RO2S5@!#91%M!{9$5A!sN6TO2S5BQ1SQ3s!sL%C!sL6XO2S5D!st1E!sN6!v{$F!$]k+S5Gg00hlS5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5!u8$SO2S5!tr$UO2S5VO2S5!xQ$XO2fuQ4sQ4vQ5Xfq!s1$xQ5Wfm!s1$zQ5Vfi!s1$|Q5Ufe!s1$~Q5TfaQ4sQ51Q5Sf]!s1$3Q5RfY!s1$5Q5QfU!s1$7Q5PfQ!s1$9Q5OfM!s1$;Q5NfI!s1$=Q5MfE!s1$?Q5LfD!s1$AQ5Kf3!s1$CQ5Jf}!s1$EQ5Ify!s1$GQ5HfxQ1QO4!s$E!w&,!}T$Q4g!#3~%Q!#3~kO!s1,M!s10~O3S5Y!#3~@5ZQ4:Q4[O1S5[!$k924u!u%&!sL&_O1S5\!sL4w!sL-e!sD4y!sD-9Q5[Q4bQ2HO1O2S5]!sT4{!sT7N!sT%^!sT4}!sT-bQ2TO1S5_!sL350!sz7Y!sz%`!sT42!sz1JO1S5a!sL44!sL1`O1S5b!sL46!sL1dO1S5c!sL48!sL01WO1S5d!sL4:!sr15O1S5!w445<!sr1HO1S5f!sL4>!xF1!#@H7aO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5n!t+4@!t+0!sj%o!sL4B!sL-!ud5D!sj1!tQ$p!sL4F!ud1CO1!sI&5H!#[l+!s$=S5qeQ5qeg00iHS5rQ5Z!}Q&|Q3]!#@D$jPS5sO2S5t!#RQ%5sQ25Q5[O4Q3|Q!s=08Q5\!s=6?Q4e!s=6CQ5]!s=6JQ5^!s=6RQ5_!s=6VQ5`!s=6[Q5a!s=6^Q5b!s=6bQ5c!s=6fQ5d!s=6iQ5!uE7lQ5f!s=6oQ5n!s=51PQ5o!s=6HQ4!tA61WQ5p!s=6[!xd+4Q3}Q5tO!#Jv1!s$9S5uO3S5veS5wQ5vQ4sQ1AQ3@Q1I!$m]7!s%~!s%IJ!#_54!s$oS5xO1S5yO2S5zO2S5{!|q$!#Q\%Q1CO2S5|Q1IQ1CQ!sM%}O2S5~Q1AQ!s+%1AQ!sH+2RO2S60O2S61!so02;O2S62Q1IQ2;!so%63O2S6!#is&3W!wI$!%2+&!uv+!#a7$Z!u&065O2S66O2S67!t4/p+01PO2S68Q1I!s3$Q!sQ%9O2S6:!sQ3NO2S6;!sQ&NQ2JO2S6<O2S6!#C<$AQ!sD-1KO2S6>O2S6?!ul3!u#22>!tz/@O2S6AO2S6B!s^4!sz$CO2S6D!t=$!sH42!u5$EO2S6F!u5/Q2sO2S6G!vn$s!vn&HO2S6I!so,6!#m#2kXS6JQ1@Q4<Q41Q1CO4S6!tR$LQ1IQ6K!u@&5x!u1%MO2S6!vD$O!tK0!sk&;Q4<O1!sp,!wA$Q!sp$PQ!sc%!x}$S!sc7=!s^,TO2S6U!s^$T!s^&VO2S6W!s^7>!s^,XO2S6Y!s^$X!s^&ZO2S6[!s^7?!s^,\O2S6]!s^$\!s^&^O2S6_!s^7@!s^,`O2S6a!s^$`!s^&bO2S6c!s^7A!s^,dO2S6e!s^$d!s^&fO2S6g!s^7B!s^,hO2S6i!s^$h!s^&jO2S6k!s^7C!s^,lO2S6m!s^$l!s^&nO2S6o!s^7D!s^,pO2S6q!s^$p!s^&rO2S6sQ5!yq$tO2S6uO2S6vO2S6wO2S6xO2S6!z<$zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=Q4sQ3@Q5zg00l4Q2oQ3BO2!|1'o!#u3%C!s</3CO2!#`['000!|E'oO2S7>Q5Hg00l\!sq%f1O3pB0000i252HapB0125Q!sM$!t$'!su/125Q1Qi267__sat81pB2126i27!s7&2!s7$7S7?Q5Hp-0Q1@Q3}g00m@S7@O1g00mlS7AQ!s3&nLS7BQ1@f!vD$Cg00njS7DQ1!sE%oHS7Eg00olS7F!s;&10WS7Gg0116S7HQ7Hg011VS7Ig0126S7JQ!sQ&Q7GQ!sG$Q!sB%ZS7K!sB:3>S7LQ1@g013iS7!#g5$CO2S7Ng014LS7Og0153S7P!sA$!x8$QO4g015VS7RO7S7Sg0166S7T!t27f3O6S7UO7g016ZS7VQ7HO1Q7SO8g017<!sZ,IO2S7Wg017^f0f2g018PS7XQ1hQ4!yC$YQ1!%@\$18jf0f2O2Q47O3dg019V!u/%f1O3O4S7Zi284__ff!w\$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xu$;i2<4__p!s4%<S7[!x>&!|V'f0O2f1O2Q3p!y7-;!s+$<S7\f!z9%!%,{;!#9$$LO!#=-27]O2!#x$$7^p,1SfCO3i2=7__arith!ty$=i2>;liafast_de!uE%>Q!z51!y{$Q!z'&Q7CQ!yo&Q7E!wj7Q!yQ9Q7UQ!yO9Q!yJ':5S7_Q1@Q7QQ!yS%7]O2O3Q!yM$:X!s8$!s>$!}i%0Q2FO1O3S7`O4Q!yU%aO7Q!y,+!t=>Q7Qg01;;S7b!sz&5yO2S7c!sp&O8Q7WQ7Z!xa%!xU%!xL%!xD%!x<'d!x<+f1!wn%f0Q!wA+O2Q1If1!t&$!xK7ef0Q3@!wd'!wY%!wJ%O4S7fQ4sQ5~Q7<!s/$|Q5}g01;bS7g!tA$Bg01<P!s1+=EO3S7h!#72$7iQ7Xg01=jg01>PO2S7jO4S7k!sz';Q!s2%61Q7:!t-&60Q7iQ!sO%l!sC$4Q79!s/$2Q63!y-+!uj'@Q3|Q7@g01?6S7mg01?bS7n!x<%@KS7oQ1@Q4=O2S7pQ!s?$Q!s:&!#>9$O2S7q!s9'<O2S7rO3O3S7sg01A4S7tO2!z@'O3S7u!zE'g01A`S7v!sx$BQ1@f2O2S7wf1g01B>S7x!#m?$4S7y!zn[!yT@!#xi$MO2Q7OQ!#4}%!%0}%2S7z!zN+{Q!#4x94O6S7|!zl/!tlQS!t#;5O6S7}!{mLN!u7$!},+zO3S7~!u5'80O8!{pCi2?4__x!#u=$?!{~%i2@4__p!s:%@S81!yK0!#5P$3Mf1O2f!$;y%3pf4!#<u'1Uf2f3O2!#<p0!|I-?!|O%!s+$@S82f0Q7^Q3V!$,T'!|a$@fCO6!|c/!{#/!t]-!{0,Q7mQ!z~'B\S83!s1%CEQ1@Q2`O2S84!zm'?O2S85O3!{>&!sR$Q!sE,>O2S86O3Q7sO3O3Q!{11!#6M+!{%%!{/-4O2S87f2Q!{&,88f1!sD&3O2S89O4!{;xN!{3-!$':%2S8:!x|&!scB!yY$8:!|%&!#|1+8;O3S8<Q7b!t%'7O2S8=!yz+>!{k]!{h96O6S8?!uyY!{o%zg01C!#4]$M!xi'Q8=!x7%O!~\'QO2!u;+@!t[;7O6S8AO7!u[s8O6S8BQ!#;7M~!wI$!#;#&S8CO8!~<E!~4%i2A4__x3!s4$Ai2B4__x4!s4$B!~P%!~H%i2C4__p!sN%CS8D!|z9!#A1'2O2S8EQ1I!~Q$!yK/F!{P%G!~|$f5!sY'Uf2Q3OQ2`f4O2O2!wJ$f6!#<W$Af8!sJ+!#<p0Q1Uf3f4O2!#<w0!#3`<A!s+$B!#3l-!s+$CS8Hf0Q3@Q3UQ3N!$7|'!#Vu$!#4'/?f@fCO:!#=j0Q4sQ67Q78Q4sQ3WQ66!#4A$Q7[Q7\f0Q3X!sq$!$9D$!#>P0S8I!#4n1!vu,!#;_+Q!#;6\|!|%HQQ!~/%J!yd$!#;/'8K!{G]}!s@;!}{=8A!t{Bz!}^-TO2S8L!tx+MO7!}E1!#DU@Q!#DP'65!~O-N!|JK!|-/!{~%i2D4__p!|N%DS8O!x@61Af!zx'0!{~/!$6J$!{T$4!|$'f6Q1Bf2!u_$!s$%Q1If2!t~$!#</F!{A%!s+$DS8Qf0Q3SQ3R!{G$W!{J1f?f@O8!{;6:Q77!s/$8Q69!{;2!$3i$R!$AJ%!s2%+01N!{F3R!{F<!#=63Q86Q7s!#<ECwf1Q89O4S8S!{|D!xt?8Jg01DQS8T!#8p'!{m&U!y#+V!{e^!tJ@UQ7bQ!#<t'O7S8W!t9Z!|^A!s@:B!tmB:Q7OQ!|m+!s$%S8X!tq+!|8%!|:NA!|@5!|8'Y!y291!}U$8PQ1Uf1!|</ZO3S8[!|;%8GO2S8\!|>&Af7!#9$&f4!|H-S8]!%yE$!|K6!#8x<!|W8^!|W?!{l$f7!|^$!#8s6=Q76!s/$;Q6<!|^8PQ1H!|\%Pf5!|Y3_!#Tr~!#Tr;Q7Q!#6u+1H!#6+'O7S8`!#6nT2J!sh,!#T=H8a!#T=0f0!$@f&8b!#T8$2J!#T878cf0Q68!vl+S8d!w[6?Q75!w['>Q!w'd!v2W1K!#9z,e!v5I!to&!uy'1KO2S8f!u|5Q!uk8BQ74!#Uv&A!#Uv'8g!sC$DQ73!sC'C!sC,h!s`'2Q!sO&FQ71!sO'E!sO'!s@$IQ70!s/$GQ6H!zuz!#TyD2rO2S8i!z}$Q!#L_'U!#SMOg01E8!ww&8iO3S8j!z}P!#aO/2r!#aO'!#hH%qf1!tu&k!{&7f0Q3Lp,2sp!$ZO$!~q1!~n~!~nE!#`,&!vlK8j!#Kq/!v\R!~X'!#Iu+8k!#_h9f0Q3K!vR<!{g+6~!{,'DQ6}Q!{E&OQ6|!s/$LQ6NQ!#_z&Q7hQ6KO4!{G,SQ6{!s/$QQ6R!sN1P!sN/WQ6z!s/$UQ6V!sN1T!sN/[Q6y!s/$YQ6Z!sN1X!sN/_Q6x!s/$]Q6^!sN1\!sN/cQ6w!s/$aQ6b!sN1`!sN/gQ6v!s/$eQ6f!sN1d!sN/kQ6u!s/$iQ6j!sN1h!sN/oQ6t!s/$mQ6n!sN1l!sN/sQ5H!s/$qQ6r!sN1p!sN'!$;VFS8l!s,%m!s>1!#u'-g01E[S8n!$;n%R!$;nkP!s1,N!s10~O3S8!$HnA8pQ4[O2S8q!{6&q!{6$!#^x$!#w6'8nQ8pQ4\O2S8r!sO&r!sO>]O2S8s!sO&s!sO>^O2S8t!sO&tQ2R!sO;_O2S8u!sO&u!sx>`O2S8v!sO&v!#Mo$!sO8aO2S8w!sO&w!sO=5gO2S8x!sO&x!#>y$!sO8hO2S8y!sO&yQ!&=O'!sO4iO2S8z!sO&zQ6@!sO;jO2S8{!sO&{!sx>kO2S8|!sO&|!sx>lO2S8}!sO&}Q2!ul<mO2S8~!sO&~!w7>;Q5mO1S90O2S91!sW%91!tQ=4;Q90O1S92O2S9!&AZ$Q93!uS=4;Q92O1S94O2S95!sW&5Q6M!sW>4O1S96O2S97!sW&7!sWA6O1S98O2S99!sW&9!sWA8O1S9:O2S9;!sW&;!sWA:O1S9<O2S9=!sW&=!sWA<O1S9>O2S9?!sW&?!sWA>O1S9@O2S9A!sW&A!sWA@O1S9BO2S9C!sW&C!sWABO1S9DO2S9E!sW&E!sWADO1S9FO2S9G!sW&G!sW'!$@ZH!s$3S9HeQ9Heg01F_S9IQ8pQ3|Q3]g01GhS9JQ1!ux$KQ3^Q!s4$Q4[Q5yO4S9LQ3|Q!s@0\!s@&M!s@4]!s@&N!s@4^Q2RO4S9O!s@4_!sZ&P!s@4`Q65O4S9Q!s@4a!s@&R!s@35gQ2JO4S9S!s@4hQ1KO4S9T!s@4iQ6@O4S9U!s@4j!sZ&V!s@4k!sZ&W!s@4lQ2!tj$X!s@4m!u`&Y!s@390!st&Z!s@42!tP&[!s@44Q6MO4S9\!s@46!s@&]!s@48!s@&^!s@4:!s@&_!s@4<!s@&`!s@4>!s@&a!s@4@!s@&b!s@4B!s@&c!s@4D!s@&d!s@4F!s@&eQ3}Q9KO1S9fO3!s$US9gO2S9heQ9hQ4sQ!#IR'1CQ42Q4<f0O2S9i!}&&i!#6\%S9ji2E1xpB112!$Xv$!s_2!#|'$!sd%k!sd&k!sd+l!s_%S9m!sb7=!s]%n!s]&n!s]+o!s]'p!$6l$9qO2!#uU$HGS9rg01I_p,2dsp,1tO2f0O2Q9jepB012EQ4sQ9mQ9q!v_$rg01K7!sS$!tu%Q9l!sO/pQ5H!sO+LU!sO0o!sO'!#CY&S9s!u>2g01N3S9t!#C'%T!#C'kRQ!#C66P!#C'$9u!xN3!#C'09v!x@%3S9!#@?%9w!v{&!x899tQ9v!x;-3S9!#@O%9x!s_G=!sZ%!#@Z%9y!sZ1!#7_&S9zeQ9zeg01O8S9{!vS&S!vSlQ!s1,O!s10!vS$|!vS@Q!}124<Q1K!s=6!$Co%!sB8=!s=%!}Y'S9}O2S9~eS:0Q9~Q1Qg01PAS:1!$iK%SQ9vQ3}!#:'$QJS:2Q1hO2O1S:3O4S:4eS:5Q:4g01RPS:6p,2fxQ1_g01S\S:7Q4Y!u]$hQ47Q3}Q1hO1O3S:8!s3$?Q5sO1O1S:9Q5uQ9gQ:3p+01U!w0fS!w;8Q!w0%::!w03S:;Q41!w1%Q1e!$zm%TQ1gg01U2S:<Q4bQ1lO1S:=Q3|Q5sQ4:!w0%!s4,!$0w%!s9'5n!sB->!sP0?!sK,`!s/'a!s/'b!s/'o!sX'!$SC$!s='[!s/'\!sF'e!s8']!s/'p!sA'd!s8'^!s/'_!s|7g01V;S:>g01WCQ:>Q5oQ5pO2!$s2$:?Q4bQ2^O1O2!sV+X!$KH$:O1S:@Q49g01YS!s|+:?O2Q5bO2!sX'!uE-:Q4Q!v,0R!s40S!s40T!s40U!s40V!v3,c!s/'!ug+!v3+fQ3}!z%%3!s$aS:AQ3}g01Z[S:BO1Q9!|q'!#Bh'!#BW'!#BF'!#B5'!#A|'!#Ak'!#AZ'!#AI'!#A8'!#A#'!#@n'!#@]'!#@L'!#@;'!#@&'!#?q'!#?`'!#?O'!#?>'!#?,'!#>t'!#>c'!#>R'!#>A'!#>0'9e!s/&!#4--6M!#4-<!sB8=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=%!#F<X!s$cS:CQ3}Q:2O1!#<]$Q:2Q:2!#<X$D!sA2!s%%5sQ1@O2Q9JO2Q5s!sQ%EO9S:FQ4lQ7X!#=K$[aS:GQ7A!%&L$2S:HQ3^Q!s9,Q!sU$O4S:IO2S:JQ1MQ:Hg01\jS:KQ1_Q!#=\$47Q:8Q:9g01]kS:LQ1e!#=J$g01_7S:MQ1@Q:;O2Q:3O5S:NQ!%'h&8Q:IO3dQ7Yg01_WS:OQ16f0O1Q16f1!&hI+6f2O1f1f0O!%Mm$@g01`5S:Pf3f2O2Q!s/$1O2O3S:Q!#hm$!#zk%:P!&it$!s/%0O2!sh&6f3O1!sA$!%89%S:RQ:Q!sB&4O1!t$$!sB&g01`_!&vW%3f0n20!%=[&12!s-%0i2F2b!$BF$Fi2G2b!$Pv$Gi2H1n!s1$HS:SQ!uW4:RpB112F!s+$G!s+$HS:Tf0Q1<Q1fQ1SQ1eO1S:UQ7XQ1@Q1eO2!uR+!sK%!uT$Q1<Q:UO2O3dO4i2I1HpB212IS:Vf4f3!u4&L!%<Z-g01aCS:W!#FI%V!#FIkT!s1,R!s10~!{E5!#Is0:Xg01bHS:YQ:FO1S:Z!xb%AQ1!&o]%Q!&oX$1cLS:[g01dTQ5ug01e\O2S:\Q:ZO2O2Q1yO3S:]!$sj%!%=t'!&4+%S:^!#o',0!v&%f_S:_!#F[%UQ:XQ:FO4!%?v4V!#D/%!&5s$S:`!%?v-SQ4gQ!u;$gcS:a!u;&bO2O1g01heS:cQ:X!se$g01ilS:d!sJ&eO3!%@U%!#K6$!yJ$1O!%\o0!wr+W!wrlU!s1,S!s10~O3S:f!wuBgQ!wh0!w75Y!w7'h!w7/S:i!uE$!w5'VQ:g!w5:W!w5&V!w5&j!w55gQ!w$%Q:cQ:g!sv&!vn9!%EA@X!t:&W!t:&k!%EA3W!%EA8V!$/S+p+01T!s'$Q!%EABZf1O2S:l!%ED3:mO!%\L/!xj1Y!xjlW!xu8U!}^Gn!xgC[!xg'o!|x2!xd,XQ:n!xd:Y!wP&X!wP&p!xd5n!xd/n!sv&!xd3!vW0Z!vWlX!s1,V!s10!|C$q!vZBrQ:Zf1!vZ6N!#:d$S:s!vc&\!s5%tO3S:u!vf<YQ:r!vf:Z!vf&!&:}$S:v!vf+1!vf'r!vf/r!sv&!vf1!|DA\!t2&[!t2&w!|D4[!|D9Z!|D1X!x_&!|DB^!v2%x!|D5y!|D0!xe+\!xelZ!xp8X!xe&z!xeB{Q:Zf3!xe86!uJ%|!uY&_!|J'}!xb<\!uS&]!uSl[!s1,Y!s10!~kE~!z<:]!y0&\!y0%;0!y0+!%68&:~!z</~!sS%!z<4!vN47!vN$;1!vN&`!s5%2O3S;3!vQ<]!vQ&^!vQl\!s1,Z!s10!vQD;4!vQ:^!vQ&!&=o$S;!%aF+5!vQ&;4!vQ-;4!sS%!vQ0!}eA`!t0&_!t0&6!}e4_!}e9^!}e1\!xH&!}eBb!wb%7!}e4;8!#;'0!xP19!s]%9Q;7O3S;:!xD<`!xD&a!xDl_!s1,]!s10!xDE;!xD:a!w:&`!w:&<!w:+!%>5&;;!xD/;!sS%!xD2!ul-a!ul&b!ull`!s1,^!s10~O3S;=!uoB>!uo:b!uo&!&>c$S;?!uo+9!uo'>!uo/>!sS%!uo-!{3Ad!t-&c!t-&@!{34c!{39b!{31`!wd&!{3Bff!%aS6;A!#9o0!wk'c!wk&d!wklb!wv8`!wk&B!wkBC!wk:!#iI&d!vc&D!vc+!%Dw&!u>%e!u>l!s1-a!s10!|qEE!yE/E!u,%!yE0!uT3f!uT&!&??$S;F!uT+=Q1S!#k~$;G!sH,O3S;Hf0!#v<&!su$!s[3!v1+f!v1ld!s1,b!s10!v1EIQ:=!v1+I!wp&}Q:BO1O3S;J!v9<g!v9&f!v9&K!u\+>Q!v1%!s@%!{X'ef0O1Q;HQ:SQ!#WJ'mQ;G!#WB&l!#WB2m!#WB';G!#WB%!#W=%;L!|k'!'Gz$l!#sh$joS;M!s7%O2dO3Q;GO3S;NQ3nQ1=Q;G!sY$!u?3i!u?&h!u?&O!u?+@f0!s?,O3i2J1b!xI$JS;Pf1Q1mf0O6!sx5h!sx&g!sx&Q!sx+?!#3_%!s@%O3g01kRS;R!#4T=j!ss&!&@O$S;S!#4T3i!#4T8!&AP-;T!wW$!w\&!#4WA!&@e7S;U!#4W&f@Q4s!{C'!vL-!t]&h!t]1!%rk&g!t]/Vp+01e!s'$!t]-S;W!t`1NfB!#=a$X!ti&k!ti5S;YO2S;Zf0Q4sQ;WQ;Y!tm$Lf@!'J]-20!%]R%e!{?%[!sA,!'D$$;V!s?%\!s?-Nf@!'0X%2d!'0K$;]O2S;^Q!%]v+;_!sW81!%{9$YO1O1!sa&`O2S;aQ1SQ2[O1S;bO3S;c!sd<b!s_+dO2S;eQ1SQ3_O1S;fO3S;g!s\82X!s\+hO2S;i!ul1jO2S;kO2S;lO2S;mO2S;nO2Q!%g5,f@!%g2$;o!%g2,S;p!tv229O2S;q!%g2$;r!sD3@O2S;s!%g/$;t!sD3DO2S;u!%g+$;v!sD3KO2S;w!%g%$;x!sD3SO2S;y!%f~$;z!sD3WO2S;{!%f{$;|!sD3\O2S;}!%fx$;~!sD3_O2S<0!%fu$<1!sD3cO2S<!&Ca$S<3!sD3gO2S<4!%fo$<5!sD3jO2S<6!%fl$<7!sD3mO2S<8!%fi$<9!sA0pO2S<:!%fc$<;O2S<<O2S<=O2S<>O2S<?O2S<@O2S<AO2S<BO2S<CO2S<DO2S<EO2S<FO2S<G!#5Z%!|U%i!'52%!'5E%f0!xY-!#57%<Hp+01NQ;of8Q26Q!%;}$1wQ26Q3|Q1vQ;]!s/'`!s/'d!s/'hQ3}Q1v!#{`+S<I!$/1%<JO6!}`$rQ<F!td39!td12<!t^,!&$L%;qf8Q29!t^-9Q!t&,L!t&&tQ<E!t&3@!t&2A!t&,Mp+01FQ;sf8Q2@!t&-@!t&-N!t&&vQ<D!t&3D!t&2I!t&,Op+01BQ;uf8Q2D!t&-D!t&-P!t&&xQ<C!t&3K!t&2P!t&,Qf}Q;wf8Q2K!t#-K!t#-R!t#&zQ<B!t#3S!t#2U!t#,SfyQ;yf8Q2S!t#-S!t#-T!t#&|Q<A!t#3W!t#2Z!t#,UfuQ;{f8Q2W!t#-W!t#-V!t#&~Q<@!t#3\!t#2]!t#,WfqQ;}f8Q2\!t#-\!t#-X!t#%<1Q<?!t#3_!t#2a!t#,YfmQ<0f8Q2_!t#-_!t#-Z!t#&3Q<>!t#3c!t#2e!t#,[fiQ<2f8Q2c!t#-c!t#-\!t#&5Q<=!t#3g!t#2h!t#,]feQ<4f8Q2g!t#-g!t#-^!t#&7Q<<!t#3j!t#2k!t#,_faQ<6f8Q2j!t#-j!t#-`!t#&9Q<;!t#3m!t#2n!t#,af]Q<8f8Q2m!t#-m!t#-bO6!sv3p!sv2t!sv,cf\Q<:f8Q2p!sv-p!sv-dO6O!$\Q9O4!#>{%e!zF$[Q;n!tI2!'T>$!#6;/+01f!#6<-ep+01RQ20f8Q1X!tS,1X!tS-f!{Q&\Q;m!t13T!t13Q;T!t/,p!#mN$~f8Q1T!t+-T!t+-g!t+&_Q;lg01klS<hQ1=Q!#@L$!#KL'i!#KLkg!s1,e!s10!#KLC<ig01lJS<jQ:AQ;]O2S<kO2O1!#BF&f<Q;]O1S<l!uc$=!#B^'2S<mO6Q;_!v^'!s>%!vY2!#C1$!vY%Q<m!sA%!sR,!sG'eQ1Nf!tN%f0O6S<ni2K1ApB212K!vj$cQ;kQ!ve&a!ve&<iQ!u-&`O2S<o!u-&g01mNS<p!wa$@g01mlS<qQ<pp!#Fy'O!%5D,!s0'Q1C!&@T1<rQ2^O2O1S<sf<Q;`O1S<t!u~&<sO2O6!uG&;aQ<sO3!v%,!tL'Q!tG+!#Iy$!tG/S<u!tJ>v!tJ$S<w!vr1;b!vm'g01nIS<x!y7$!vr%SQ<wQ2[!tp$@Q1=!#H|$Q1SO2S<y!tl$h!&F;%!t]'S<z!s;$M!t{$!u+&f0!tg>{!tg&|Q2[!},,}!t+&47Q<}!tO&2[O2!t$-!sx&2^O2!sa$dQ<zg01nfS<~!}}'6Q<ug01oHS=0!tu,!$}X7h!$}X'hfMO!$}X0=1Q=1O4S=2O6O8!ys&`O2S=3f0!%El%!yn%gQ;j!yn'e!yn4dO2S=4!yn+20_S=5Q:@Q1UQ2qQ1CQ<r!&Qi$2!y>$=6f<Q;dO1S=7!y>&=6!y>/eQ=6!y>/!st3v!st+S=8!xh2f!|W,!xc1=8Q3_Q!xO+!x@/!t-3{!t--9Q3_!x/+=:!x/,=:!x/&3_!x/+!so2!|L,!st%!sq$dQ<zQ!x:1Q!wH0!vm$;!wH-!w?&i!w?4hO2S=<!w?&!}i%1f<Q;hO1S==!#49'!s@&O2S=>O6Q;j!vx+!tS&Q!#8{3g!#4?,!sm/f!~j%M!se2!#9W+!#4R&!ti$?!u;,!#:^/;We!#SO$f:f1g021gf1Q<IQ1xQ7Yf0O5O2i2L2Hr!tP$L!s+$0S=@O4S=AO4O4i2M3Hms!t%$M!#Yk$i2N4__rc!s4$N!sY$Mi2O4Hinv!s4$Of1f0O2n211!}a$1012!}j&!sF$Ii2P3Hf!tB%P!sSEQ2H!'x^$Q!sRC!s+$1!sL'0!sL-12E000i2R1e!u-$Ri2S4Hsok!s4$Si2T3Hfb!s3$Ti2U3Hv!s3%Ui2V5Hpin!uy%Vi2W4Hsc0!s4$Wi2X3Hs!v$%X!tK$!#Xh$3p+01Jf4f}p+01FO8!#hN5!&N[0mp!&NB-=BQ!&L|-ei2Y2E!$7g$Yf0O1g0232S=CQ3mO1S=!#KL$@p!&Lv&3oQ!&L>7!&K|0pp!&K|-!&Jz-pB1!u@$112!zY%4Q3uQ3vQ3w!&A6$Q46Q1yQ48Q4dQ4eO4S=EQ!&BE+=CQ4hO1!&B#2=EO4eQ4jO6Q!&Aj6!si,O3S=FO4S=GeQ=GQ!&Ae$4qQ=F!&?x5!sP%HeQ=HQ!%|s'5{Q7=Q!%^r-!%^&:!%]qB!%Up@Q86!%]`&pQ!%]E%=I!%?n1S=J!%?q6!s1&!%U-$f3Q87!}i$!%'B@g023KS=K!%/@U!%@9$!%S{$FO2S=LQ8;O3Q8TQ8<!%&{&6S=M!%@IZ{Q8?!%]Y^8A!sd\!%?~B=LQ7O!%Am+S=N!t9-!%]n$!%?|U!%RL/!s+$CS=O!%RD9!%7W$U!+9R%!#BP$=PQ8FO3g023oS=!$Db%S=!&bx&3Mf2O2f5O2Q1AQ8Ef7!s0$f9Q1Bf6f!$y?%BQ!%^c$4!s7%!#dA'!s+5!%R5J=Sf!%u8%p+01RO2S=T!%_9$p!%I1'!%R>07f@f!&%;%;!vQ$!%_J8!v34!|^5!%^w1A!%la$!sB8@!sB/5!}G3!sT,pO3!}R&!#K9%!%JE?!%_E$!}R2!%_U$5O2!}YFQ!|P\8AQ!%^>]8B!s@<!%\~;9O6S=U!%\~t:O6!%\{1!%=9mNQ7OQ=!%K&&Q!~&1!%]^%!~+Wi2Z4__x5!s4$Z!~:5!s+$DS=V!{6?!~F+4!#Ek,8FO3Q!~>'!%K:%IQ=P!%]N%!%KA$!$m#$Uf3!%]j%!~=%3QO2f9!sM';!sJ+!%]j/!$mb%f8!~n$f8!%^C&IQ1Uf5f6!%^&>!#3#HZ!#3,4!s+$DS=W!%^B/Wp!$M{$!%^J<7!%^L$!#34$>!#34-!%81%!%^Q0!%^#6!w>0!#<L4!}s02Q89O4f1!%j`+!}vD!#<La2=O2S=X!#<L+J!#<L'!%Ul\!%_9]!%U?Y!%^Y4!tDP=!%D<A=X!%H,/!}z/N!}xZ!}d6i2[4__p!~2%[S=Y!y]<!}o%8FQ8P!}c24Q1IQ8Zf2!}<'!%V013!%_R/Af:Q1Bf5!%ta$Q1If4!&>5$=Z!}0R!||6!s+$[S=[f0Q=T!%VO-!},6!|x%!|v%<!|v6!%`40!%_W6!%_Z?5Q=I!#<;<!%_JD!|u:8V!|5E!%^2D!%\a,!zuq!%L3%z!zu~!xV$!zm%\!wT<8[!zb,8\Q8]!z8+3!#9L%!z-o]!z-4!%]W;!z-9!%H53!%8b%Q!%/w%!$}u$:5Q:4Q!$}<+Q!$}7-1y!$}7,=^Q!$}&3!${h;Q!${c%oO1S=_Q:A!$4G&Q94Q!$iO,!$i?,:EO9S=`Q=FQ7XQ!$hb3!s@$O4S=aO2S=bQ1MQ:HQ!$h]1!tr%!$h7/=a!$h7$Q!$d><Q:WQ:XQ:YQ=`O1S=c!$bZ7Q:[Q:\Q=!+^7%yO3S=dQ!$b/3Q!$b&0=`!$<h'!$ah7Q:a!tD&e!$L}'!$a^$Q:d!s@&fO!$aYH:gQ!u20=dQ!$_e1=gQ!$_e3!tp/!$_K7!th-!$_K%!t`:!#XN5!$_10pp!$_1-!$^+::n!u=5!$\;A!u:/!$[y7!u:-!$[y%!u:4!tL'rQ=c!$ZD,=dQ!$YyB!tL/!$Y_7!tL-!$Y_%!tL2!vX7w!vX4!$YE'!$X@4:{Q=c!$Vc,=dQ!$VC?:~!u+/!$TO8!u+-!$TO%!u+4!t:'!$T+?;4!t:0!$R87!t:,!$R8&!t:0!v>6!$Qv0!v>$!$Qv'!$Pq4=dQ!$PZ?;;!tr0!$Nf7!tr-!$Nf%!tr2!$Nf/;>!sx0!$Lo7!sx-!$Lo%!sx-!uj7@!uj4!$LU'!$KS<;C!tX0!$I\4;E!tX/!$H&%!tX0!s`%!$Gh2oO1S=hp!$Gh-=i!$GhD;IQ=_!t=$!$Ey2!$E_/!t$%!$E_6=i!$E_/pQ=h!#uG&oO!$E_1p!$E_'=h!$E_0=j!#lZ&!$E_$oQ1QQ!$EZ%o!$EZ$=hO3S=k!#mi%=hQ!$Di$p!$Di,!$DO0!wY$!$DO&Q!$DJ4!$D00!sT$!$D0'!$C'F!sX$!$C'';Zf0Q!#mK$!uJ$!#mD%!s+$!#m<%!s+$O!#l3GP!sLH!#m#c!tl$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!#lL`!vH$!#lL+l!#lL0!s/$Yf0O1n10212J12001021112R1112!$|3$J!s+$0i2\3Ec!#l{$\!z@%CQ3cO1Q3eQ!'>H-!'>'1!'=-,!'<t<aO!'<t-aO3O7Q3kO2S=!#;e-1Q3m!#lz%!#lP'L!$+t%M!$+tk!'7V,J!s1,I!$+tE=nO3S=o!'0T,f!%&h&4gQ=n!'1m'=n!'1m&=p!#nl,L!s?$fO4eQ!'1h$=oO2S=q!#nw-!sJ%lO4S=reQ=rQ!'1K1M!v-&N!v-lL!v9;!v-EsO3S=t!'1H3MQ=s!u:&ueQ=uQ!'1C1O!$I7$=v!'1C=O!$I7$=w!$I7$=x!sG6@O2S=y!$I:$=z!sG6DO2S={!$I=$=|!sG6KO2S=}!$I@$=~!sG6SO2S>!$?a$S>1!sG6WO2S>!'wH$S>!u<7\O2S>4!$II$>5!sG6_O2S>6!$IL$>7!sG6cO2S>8!$IO$>9!sG6gO2S>:!$IR$>;!sG6jO2S><!$IU$>=!sG6mO2S>>!$IX$>?!sG6pO2S>@!$I^$>A!sG51RO2S>B!$#/%LO1O3S>C!sN6TO2S>DQ1S!$S|%M!#cU+!s[%E!s[6XO2S>F!t'&K!sN%G!sN6!w2$HQ!$RZ+>I!%Ve$>JO2S>KO2S>LO2S>MO2S>NO2S>OO2S>PO2S>QO2S>!u=$!xc$!tw$UO2S>VO2S>!xV$!tV$YO2fsQ4sQ=xQ>Yfo!s1$zQ>Xfk!s1$|Q>Wfg!s1$~Q>VfcQ4sQ>1Q>Uf_!s1$3Q>Tf[!s1$5Q>SfW!s1$7Q>RfS!s1$9Q>QfO!s1$;Q>PfK!s1$=Q>OfG!s1$?Q>NfC!s1$AQ>MfB!s1$CQ>Lp+01@!s4$EQ>Kf{!s1$GQ>Jfw!s1$IQ5Hfv!'1PS!}a$!$=%+O!#4'k!'1E,LQ!'F\4!#3v0>ZQ!'184=!'0j&>ZQ!'104=y!sD,!'104={!sb-!'0x3=}!sD-!'0h3>0!sD-!'0`3>2!sD-!'0P3>4!sD-!'0H3>6!sD-!'0@3>8!sD-!'083>:!sD-!',J3><!sD-!v+4>>!sD-!'/x3>@!sD-!'/83>B!sD-!'/03>D!wL-!td5F!sb-!'/$3!~-%!sb&!'/$V>[eQ>[eQ5rQ>Z!z|%5uO3S>\eS>]Q>\Q!$'_$!&~$'!s+%!&}p$!&}O$!&|n'!&{p,65O2S>^O2S>!&vP/!{<$O2S>`!sQ&M!&|a$>aO2S>b!sQ3LO2S>c!sQ&L!&5M$>dO2S>eQ7!t1$fO2S>gO2S>hO2S>iO2S>jO2S>kO2S>lO2S>mQ!&sA&!$>A1!&js%AO!&0u5Q7dQ!&fZ-!sK2O4S>n!v9$~Q>l!$-f+>k!$-f+>j!$-f+>iQ!$-f0Q81Q!&^3:>fA!&^36Q8DQ!&QrK=!sl$!&Qr8>hQ!#rG3Q8OQ!&JVA=f>!&JV6>_Q>!&0h$;Q>^!&@v8!sg$!&@x%!xF%!$BI0>o!tT'YQ!&BSDPf5!t[$!uT6>bQ>f!s/$`Q>a!t[8O!$Cy'Op+01K!xl88aQ8c!$&n-O!sY=!tH&e!&?@%>cQ>d!&;K~!&;K:NQ7b!&;@;S!&B]I>p!&:a,I!&u2C>qf0Q6>!~S$p+01JO!&:Q~!&:Q+8e!#lr-e!&9UUIf0!&&%&!&B#6f0!uu%!uP$!xj%!uW7O4Q!&4A%>r!#>]5!%}~,!#>Z$!'V+wMQ!'UtB>s!&4+$>!&2a%>t!&-#9>s!&4+$>!&2a%>u!sO>]O2S>!&2a%>v!sO>^O2S>!%qH%>w!&4+9>s!&4+$>!%q8%>x!sx>`O2S>!%q,%>y!&3[9>s!&4+$>!&2a%>z!sO=5gO2S>!&2a%>{!&4+9>s!&4+$>!&2a%>|!&0]9>s!&4+$>!&2a%>}!&1_9>s!&4+$>!&2a%>~!sx>kO2S?0!sO%?0!sx>lO2S?!&3&%?1!&4+9>s!&4+$?2!sO&2!w7=90O2S?!&3K%?3!tI=92O2S?4!sO&4!uC=94O2S?!&3l%?!&3l:>sQ96O2S?6!sO&6!sO>8O2S?!&45%?7!sO>:O2S?8!sO&8!sO><O2S?!&4V%?9!sO>>O2S?:!sO&:!sO>@O2S?!&4w%?;!sO>BO2S?<!sO&<!sO>DO2S?!&5@%?=!sO>FO2S?>!sO&>Q!&2|`??eQ??eQ9I!t&$gO2S?@eQ?@Q!%~j3Q!%~e'!&BjwOQ!&BZB?A!%~U&?!'8'%?B!%}tB?A!%~U/?!&7^%?C!s_G!%~U$?D!sZ&D!%~U9?EeQ?EeQ!%~P'!'ZrwNQ!'ZbAQ9}O2S?FeS?GQ?FQ1QQ!%}@'QQ?AQ:!vc$HeS?IQ?H!#~h4:8!#~U2S!u9f!%|N,PQ!&$S4S?J!$#_5RQ1g!%hJ$Q!%hC&Q!%h>6Q!%h9,Q!%h4$?J!%h4&?K!%h45!#~{A!x/%!&/-wQQ!&-vB?L!%YIBV!%O}%?M!#uX;SQ?L!%=|9T!v|&SQ1gO5S?N!#k,-SQ4g!sa$!%<J'?L!sS%!%bwQU!v[lS!vf/!&&t4!v[2O!v[CW!v['P!v[<TQ?O!v[:U!$/:,O5S?Q!v[5O!v[/O!sS%!%bdL!$,'0mp!%h/'!uI&!%8b+T!%F80S!v?%1C!+0R%!%8_&!$-O0O2S?R!$',8!w~%!%gwwTQ!%ggB?S!w~-!%g;3?S!wU/!$-T5?S!w;/!v%$V!%a;AX!u_lV!uj:!#mlD?T!%a89:sQ:lO3S?U!zc<WQ?T!v40!$0h+!$-$&?T!v4/T!s\%!%`aD!$-r,!zA'Y!zA9X!zA1W!v+%!zA4!}8+:tO!%?q2?V!$-y2!we%!%ezwWQ!%ejB?W!%`'9!%_z']!#3F&X!wa<Z!u:&[!u:lY!uE:!yyFY!#4x9[!#4x%Z!#4x%Z!xc+!#f0&?Y!yU/Y!sS%!%_zA;1Q:xO3S?[!v<<[!v<&!%eewYQ!%eUB?\!|D0!$6T+!$4+&?\!um/\!u%%!%_>B;5!|B4]!|B9\!|B1[!wJ&!|B<;!%I54?]!$4}2!wF,9!sW$S?!$?m<^!wF&_!wFl!%^\,!%d8,[!z\G_!z\:_!z\&^!z\&!#;\+!#m&&?_!wm/!uP&!%^g<_!ul&`!ull^!uw;!ulEa!ul/!$:W,!$8Y&?a!uR/a!u6%!%^J@!$9G,!z?'a!z?9`!z?1!vX&!z?=!#5M$!+w07S?b!$9[8!%bu~1_Q!%beB?c!ym:c!ym&b!ym&d!vS+!%]x0c!u-la!u9:!y<Fe!xs/e!u,%!%]x4!$>B,=!%ZK%!$>B&S?f!$<l2!sS/!ug/!%bywaQ!%biB?g!%]I,?g!wA&!%]I'?h!ub2!$@:+!%]/&!%c2$!$>N0?fQ;LQ!%[r7!$?8,!%[X%!$?7+012JS?i!%[S2!$@@,!%[9&!+z:'!$=h5Q!}>4g!}>9f!$t4,?jp!%9@&d!}ADj!}A9k!$>m7!uf-!t]&f!t]1!%Zr&e!t]/l!tX$!yb&!t]+S?m!t`0!%Zi'i!%Zi5?nO2S?o!%Zi$?mQ?nQ!%Zi>c!x_%!%WA-~Q1SQ?l!s?%qQ1AQ!%Z>-!%Yt%^O1S?rO3S?s!sB-e!$3&$?t!s7'!%Y2&d!st%uO2S?vO2S?wO2S?xO2S?yO2S?zQ4sQ;pQ!%Sk1g!%Sk$!%SO$LQ;oQ!%RY<g!%RY$!%RC$HQ;qQ!%R%<g!%R%$!%Qk$DQ;sQ!%QQ<g!%QQ$!%Q;$@Q;uQ!%Py<g!%Py$<Qf{Q;wQ!%PI<g!%PI$<SfwQ;yQ!%Oq<g!%Oq$<UfsQ;{Q!%OA<g!%OA$<WfoQ;}Q!%Ni<!,&$%<YfkQ<0Q!%N9<!,&9%<[fgQ<2Q!%Ma<!,&J%<]fcQ<4Q!%M1<!,&[%<_f_Q<6Q!%LY<!,&l%<af[Q<8Q!%L%3!,&w%<cfZQ<:Q!%KQHS?{!{z$pQ?y!st2!%KT8!zs$!#4N$p+01PQ20Q<fO6S?|!so$qQ?x!so3!%K:4?j!sm1TQ1~Q<gO6S?}!x9$_Q?wQ!%Jv7g!#8lk!%Jk,!%oO,c!#;UF~Q!%Jf0Q<lQ!%JO&<npB212KS@!#3u$sQ?v!%IR2?~Q!%IG'!%Gt5!#5D$O!%I=G@1!%I=&@2Q!%I6'@2O2O6S@3!#4P+@2O3S@4!wc'!tF7!#8C$!tF/S@5!tI>6!%GS$@7O1S@8!xR/?r!#:d'@9!%CX2@7Q2^Q!%I%1!tJ'S@:!%I%,|Q2^!sp,;g024LS@<Q1hQ@:Q1y!s~$@!#6l&hQ1i!$OD$Q1yO3Q=C!sn%!&M&$O1S@!%JS&!s@+1f0O!uS$!se'!';]%y!#99&S@>Q@=!sF,!&N[$!sF,g024h!tC%!&M\:]1y!u8$]!#A6$S@?!u,&@>pB1!s>$1!s>$!#>E&!z\%!$+_$1!$p|67qg025IQ1@g026!&qA$26S!yC'7rO3S@A!%-Z=y!${<wQQ8T!$os,6S@B!$&&'@B!$opH!x@'!wd$0f1!$v|/!wy&2!s;-S@C!#>&,!$o,%!vf%gp+01hfR!$&81!s4%IO4S@D!xF'yQ@:O3S@Eg0271S@F!s<';!%OT&^O!%OT-C!%OO%^O3d!%Q&-eO2S@Gf0O6S@!&Qc%Q@5Q!%OU$!#B2%!$2Z6g!$2Z'!#EO$O!$2Z6>pQ>qf0!$9l%fQ1K!sY%!#Je$!u\24S@IO6O8Q!%O{2?tQ?u!%O{2?~Q!%Op'!%L|2@1!%Ok-@JQ!%Od'@J!#3l$K!#@z+@JO3S@L!#3l+!ss36!%Nb+@MO1S@NQ<Y!#3$3MQ2`!#3$+!~q/=9Q2`!~q,OQ@DQ@EQ!wx,O!wx'`O!%OE:C!%O@+2`O3dQ!wy'P!wy,!v\'!%O7=?~Q!%O+/dO1Q!%N}1dO1O2O6Q?u!v0+!y=%1Q<eQ=>!vW&!s<,!%O\+3eQ!%NG-S@!$Is/Q?meQ=@!s3%!sH$!$_H~!$_H~!$_H9!#VV/=BQ!$\a-!$^b,Q=D!$\j%=o!%Ij,f0Q=CQ=p!%JU/LQ=n!%JU%!$Z\5=FO4S@ReQ@R!$Z\%=t!%JB3MQ=s!sP&SeQ@SQ!$Ea->mQ!$BZa=OQ=Sf0Q68!%AW+!$@2$!$A{05f>fA!u0$!%AW6Q=VQ!%6F6P!$Bv>5!$Bx$!s{%!%6F8!$B}7=YQ=[!u%%!%,V1!t=2!t0%!t-%!%,V5!$C41!$BW'=\Q=]!t-4!$BZ;!t-9!$;J3!$,<&!$,1%!$$-$!$#l9!%#C4SQ!#~b<!$~d$!$~C@!#~F/!$~CI?L!$yp3!#|bB!$ph,!#|H8!$ph+!#|H&!$}fK?O!t]5!#zdA!t]/!#zJ7!t]-!#zJ%!$}cM!#zJ/pp!#zJ-!#y\:?S!u:-!%#e3?S!%#eA?S!u$/!#x7%!$}Q:?T!$}Q3!#vOB!tL/!#vO7!tL-!#vO%!$}QEv!vF4!#vO'!#uV4?W!$}Q3!#sr??Y!xT0!#q~7!u+-!#q~%!$}Q;!#qp??\!v@0!#pK7!t:-!#pK%!$}QC5!v>4!#pK'!#oR4=dQ!#oD??_!v-0!#mP7!tr-!s\&!$}Q<_Q?a!${w/!#kv7!sx-!#kv%!$}QA?!uj4!#kv'!#jt<?c!uR0!#i54?e!tX/!#g[%!$}Q5!#g--!$|G$!#g['@T!#g[D?g!$}I&!#ey?!t$%!#ey6@TQ=jQ!$|9-!#eO$p!#eO;!#S3$!t;'!#eOB!$|g0!#dJF!sX$!#dJ'!#c?:?zQ!#Z\-!#Yw-!#Y<-!#W,-@3Q!#UX'@8Q!#TIC@:Q@;Q!#Sv-@?Q!#Q]6!%c^A7pQ!#QE?!%N#-!%Y,$7f4!%My+!+9g-!'|d%!%N4~!u:$8O2S@U!%cZ6!%D9B!#RS,!%MpT!tn?@U!%bU/!$Vg,@B!%bP_!x'2=RQ@C!%K`%Bf5!%VU&MQ1@f3f4!#T',!s+8!%aN=f!$]O,i!#Qs$i!#CH'!#T]%NfR!yo$!$`a1!#Td,VQ@EQ!#Se-!#RH?@KQ!#QF'!#P{I@OQ!t3&!#OwA!#NR~!#NR~!#NRgl!#NR:!%-6F!sT$\!sTK!#:S5!#6,%p!,I1$fp+01!-e+>p+01!-e/-@W!,R1;!sq,O!#u~+@Wp!,LC'Q!,R:0!s?,O2S@XO!%/Z,@X!,EP<!-eAAei2^4Hmc'!ux$^i2_4Htt!s4%_i2`4Hsp!s4%`i2a2_H!s_$ai2b3HS'!s3$b!xb7!u_%i2c3HL!sf%ci2d2K!tG%di2e3K3!'1_$e!sf+0!yp9i2f3K3!s3%f!t;=!sS'g3K29!s3$g!sSEh3K28!s3$h!sSEi2K7!s2$i!sREj2K6!s2$j!sREk2K!%[2$k!|sCi2l3K1!tS%l!sSEm3K1!tT%m!sSEn3K1!#^/$n!sSEo3K1!x:%o!uVEp3K1!xZ%p!sSEq3K1!s3%q!yo?r3P1!x#%ri2s3P1!+?2$s!ycEt3P1!w5%t!t\C!s+$3!u&Eu2HK!s2$u!u%?v3Hnl!sM$!&,I$2i2w2H!%;[$wi2x2HG!s2$xi2y2!sP&!#lA$!uR%Hi2z1m!s1$zi2{4regs!s4${o").
Qed.

Lemma tz_blk : forall regs m n c,
  GREGS regs n c 0 -> 0 <= n <= mc -> 0 <= c <= 15 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x538)) : word) m s6p_rom)
           (mkst R (if n + 1 =? mc + 1 then ((waddr! (AddrP.f_send_tree + 0x544)) : word) else ((waddr! (AddrP.f_send_tree + 0xa0)) : word)) m s6p_rom)
    /\ HREGS R (n + 1) c 0 0 138 3
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb Hmc Hsp.
  intros regs m n c HG Hn Hc. gregs HG. kd HK.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof Hmc as Hmc'.
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - run 30%nat [true] NoReads GP [S; 0; 0; 0; T; mc; n; c; 0; 0; 0; 0; 0; SP; 0; 0].
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold HREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - run 30%nat [false] NoReads GP [S; 0; 0; 0; T; mc; n; c; 0; 0; 0; 0; 0; SP; 0; 0].
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold HREGS. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FRAME (m : word -> option byte) (v : list Z) : Prop :=
  match v with
  | [v0; v1; v2; v3; v4; v5; v6; v7; v8] =>
      cell DPImg.psegs m (SP + 72) 8 v0 /\ cell DPImg.psegs m (SP + 64) 8 v1 /\ cell DPImg.psegs m (SP + 56) 8 v2
      /\ cell DPImg.psegs m (SP + 48) 8 v3 /\ cell DPImg.psegs m (SP + 40) 8 v4 /\ cell DPImg.psegs m (SP + 32) 8 v5
      /\ cell DPImg.psegs m (SP + 24) 8 v6 /\ cell DPImg.psegs m (SP + 16) 8 v7 /\ cell DPImg.psegs m (SP + 8) 8 v8
      /\ Forall (fun x => 0 <= x < 2 ^ 64) v
  | _ => False
  end.

(* [comment removed for export] *)
Lemma exit_blk : forall regs m v0 v1 v2 v3 v4 v5 v6 v7 v8,
  KREGS regs -> getr regs 1 = ra -> FRAME m [v0; v1; v2; v3; v4; v5; v6; v7; v8] -> mapped m SP 80 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x544)) : word) m s6p_rom) (mkst R ra m s6p_rom)
    /\ getr R 8 = zw v0 /\ getr R 9 = zw v1 /\ getr R 18 = zw v2 /\ getr R 19 = zw v3
    /\ getr R 20 = zw v4 /\ getr R 21 = zw v5 /\ getr R 22 = zw v6 /\ getr R 23 = zw v7 /\ getr R 24 = zw v8
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r [2; 8; 9; 18; 19; 20; 21; 22; 23; 24]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hmc Hret Hsp.
  intros regs m v0 v1 v2 v3 v4 v5 v6 v7 v8 K P1 (C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & U) MF. kd K.
  repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H as [? H] end.
  pose proof HLb as (HS' & HPB' & _); unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'. pose proof Hmc as Hmc'.
  pose proof Hret as Hret'. unfold mapped in MF.
  run 20%nat NoDirs [RVal (EVar 49); RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53); RVal (EVar 54);
                    RVal (EVar 55); RVal (EVar 56); RVal (EVar 57)] KP
      [S; PB; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0; 0; v0; v1; v2; v3; v4; v5; v6; v7; v8].
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ _ _) =>
      exists R; split; [rewrite <- P1; exact Hms|]; clear Hms
  end.
  repeat split; try (let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; first [reflexivity | f_equal; lia] end).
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
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_send_tree) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_send_tree + 0xa0)) : word) m1 s6p_rom)
    /\ CI m1 m1 ds
    /\ HREGS R 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)
    /\ getr R 1 = ra
    /\ FRAME m1 [bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18);
                 bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21);
                 bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24)]
    /\ mapped m1 SP 80
    /\ (forall r : reg, reg_in r (2 :: CLOBI)%bv = false -> getr R r = getr regs r).
Proof using HBR0 HLb HPBL Hdl Hlen Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_SendTree6_1p ()) [] "#7Fbp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g009KS1?Q1=g009eS1@f0g00:fS1AQ!t8$79S1B!s~$!tK$CO1S1Dg00;IS1Eg01joS1FQ15Q1DO2dO3O2g00;eS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gg00<iS1Jp,1Sg00I]S1Kp,1tO1O2S1LO1S1M!t-/2!t--!v&%1!v,+NO1S1OO1S1P!t;-P!t;,p,2mc!t~13!sv1!sp&Q!sf-Q!sf$S1R!si'sp!si14!si-3O1!sa-!s7%!sf&SO2p,2raO3S1Tg027MS1Up,2dsO1p,4HBR0g028dS1Vg00>cS1W!u\-!u_%!s+/!s%22Q!uq%XO1!s$,S1Y!s5/!s9%Z!s}7!s/%YO1S1[!sW3\!tV:!sO4]p,1Fp,4mem0p,1Sp,1pp,3PBLp,3mem!ud%;f1Q!up+g005dS1^g029e!sR'2dsO2S1_Q!s>$;7S1`Q1?g02<QS1ag02=_S1b!sN$f0O2S1cQ1cO3i202t'pB1120S1dQ1^Q!s_$Q1ag01I_S1e!sZ-fQ1fO3!sT'g!sT$?g003nS1hg02?7Q!s-$@IS1i!t|&O2!tq%O3S1jg02AhS1k!sB+S1lO2S1mO2S1ng00=FS1oQ1>!s%$o!}7%3LS1pQ!~7&8!vU%qO1S1rpB1000S1sQ1s!uo$0=`S1tQ1Wg00?jS1up,2fxf;!z,$<!wZ1!s%2!y+/!s%%!~3$vO1S1wO1S1x!wy'y!x21!s;%zQ1EO3S1{!w}%g00@kS1|O5Q!tS'1!tS=!y5+!t%8}!t%&~f0Q1|O5S20O3!xV%C?S21f0f0!vo%3S22!u~%C3S23f1g006[S24g026SS25!|k$g02DT!sW$p,1tQ24O3S26Q24g00DKS27Q1h!x6%EhS28O3S29g00FAS2:!sA%Q!s<%;O7S2<!xt%!#4z5!~7%O3S2=!}~,2>!u0%G@S2?f0g00YFS2@!t>$1`5S2!vB%@!wz&!sp%8O1S2B!ss&CO2O2Q!sY$Q!sT81Q17O1S2DO1S2E!s\&F!s\C2Q!sW%GO1S2H!s\&I!t:E!s\%JO1S2K!s\&L!s\CvO1S2M!sT&N!uFFCO1S2OO1S2P!s\&Q!uFE1HO1S2RO1S2S!s\&T!t:F!s\$UO1S2V!s\&W!s\CXO1S2X!sT&YO2O2g00YfS2ZQ1hO1O3!s$4!ze%2HXS2[!xt$JoS2\p,2sp!sx$xO1S2]O2S2^Q2]O3S2_!~`$5O1S2!#50$0B6S2ag00F^S2bf0Q2@Q2`!td'Q!t\&cg00GeS2dO3S2e!tg$I=S2fO3S2g!#:r,f1O2S2hQ1@f=f1O2O3!#3c$i211rpB1121O2!s$,i222m1pB012!s4$31R!s3$3O2f0Q1_Q1n!{~$dQ1mQ!#5$/!#4Z%Q1tQ1W!~{+?Q!#3@&!~A$Q!~A&Q!~-$Q!|s%!|I$Q2?!ua%!wR/?Q!{|9?Q!{^9?Q!{@9?Q!zz9?Q!zd9?Q!zF9?Q!z$9?Q!yb9?Q!yL%Q!yGAQ2_Q2`Q!w~+!wu%A!wu/!wp5!wj'!we/!w\%^Q1gQ1l!weGC!we`C!we:C!we:C!we:C!we:C!we:C!we:C!we:C!we:C!we_E!weU!w\%^Q1jQ!#>i'!wlGG!wl`G!wl:G!wl:G!wl:G!wl:G!wl:G!wl:G!wl:G!wl:G!wl_I!wlU!wc-f=Q1_!wV$^g006?S2iQ24g02I\S2j!#Cs+2kQ2iQ!s8+Q1BQ19O1S2lO2S2mO2S2!#65$^Q!sh'K8S2o!sh+g007WS2pQ!s:+g00MVS2qQ1QQ!sm%rO2O2S2s!sl/LRS2t!tV-u!s@$!s8'!#Ew%2S2vO2S2wO2S2x!z/GL!z/`L!z/:L!z/:L!z/:L!z/:L!z/:L!z/:L!z/:L!z/:L!z/_N!z/T2nQ2x!sv$sQ2w!weGP!we`P!we:P!we:P!we:P!we:P!we:P!we:P!we:P!we:P!we_R!weUsQ2wp,3HLbg00KL!#R6$!#R/-O4!~:/p,1SO2S2yQ2iQ!#Ws'LNS2zO2S2{Q!~2%!#Ek%!s%/!#Vo$2|O1S2}O1S2~O1S30O1S31O2S3!tp$S33!t</g00N3S34p,1p!~a$35!tF%Q!s:'!~c+36Q3!sg$7O2S38!#5&$O@S39!sq${!sX+O2Q2iQ36!u@%O2S3:!sS&ZS3;p,1F!uN&!u;$wO1S3<O2S3=Q2B!zG%!sL5!#QH4!s2$2UO1S3>!#Oz'3?!s1,@O2S3AQ1Q!szA1Q!s[,O2S3B!sB$7O1S3CO3!s]'!v+23!x]%S3DO2S3EO2S3F!}0GU!}0`U!}0:U!}0:U!}0:U!}0:U!}0:U!}0:U!}0:U!}0:U!}0_W!}0T33Q3F!xi$8Q3E!weGY!we`Y!we:Y!we:Y!we:Y!we:Y!we:Y!we:Y!we:Y!we:Y!we_[!weU!w\%^Q3:Q3D!weG]!we`]!we:]!we:]!we:]!we:]!we:]!we:]!we:]!we:]!we__!weU:Q3Dg02Mm!wI$ZQ1\Q!#elHfWO<!#Wm$O2!sb1!sI%!s]'2dsO8S3G!sR%P=Q1W!sI/2dsO4S3H!xv$!#L]+^g02QG!sR/p!sR+I!sE%RPS3J!tx03memO3S3K!v?$[!t5,Q2zO3S3L!s>/!#8;3S3MQ1=g0232S3N!vv$r!t%&f0O1g016ZS3OQ1qO1S3PO3O1Q!sN,3memf1O1Q!s@%!#Y5&41x!wN$4S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3W!xE%3GQ3W!|4Gb!|4`b!|4:b!|4:b!|4:b!|4:b!|4:b!|4:b!|4:b!|4:b!|4_d!|4U!w\%^Q3HQ3V!weGf!we`f!we:f!we:f!we:f!we:f!we:f!we:f!we:f!we:f!we_h!weU!w\%!#3G-3U!wlGj!wl`j!wl:j!wl:j!wl:j!wl:j!wl:j!wl:j!wl:j!wl:j!wl_l!#Y%T!wc0^Q3IQ3T!wlGn!wl`n!wl:n!wl:n!wl:n!wl:n!wl:n!wl:n!wl:n!wl:n!wl_p!|ZU!w\%^Q3KQ3S!weGr!we`r!we:r!we:r!we:r!we:r!we:r!we:r!we:r!we:r!we_t!weU!w\%^Q3LQ3R!weGv!we`v!we:v!we:v!we:v!we:v!we:v!we:v!we:v!we:v!we_x!weU!w\%^Q3MQ3Q!weGz!we`z!we:z!we:z!we:z!we:z!we:z!we:z!we:z!we:z!we_|!weUMQ3Qg02SW!#L\St!#L\&T^S3X!#K_'Q3=g00bQS3YQ!s%7g00c0S3Z!#]C$[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3a!#kZ+O5S3b!y^$!t9-!#]k%2lO2Q3a!#_o+5S3c!sR33AQ3[!#m>+O5S3d!sJ4BQ3]!#nN+O5S3eg02U`S3f!sL-!t5&Q1!$-S%3YQ3Z!#MM&g02VcS3gQ1hQ!$4c,O7S3hO2S3iO2S3jO2S3k!#LO%bQ3k!|#Fp+01@!|&_!sg%!|,8!sA&F!sA=I!sA=L!sA=N!sA=Q!sA=T!sA=W!sA=!|E\p+01B!|HU!w}%^Q3cQ3j!x-JD!x-cD!x-=D!x-=D!x-=D!x-=D!x-=D!x-=D!x-=D!x-=D!x-bF!x-U!w}%^Q3dQ3i!x-JH!x-cH!x-=H!x-=H!x-=H!x-=H!x-=H!x-=H!x-=H!x-=H!x-bJ!x-U!w}%^Q3eQ3h!x-JL!x-cL!x-=L!x-=L!x-=L!x-=L!x-=L!x-=L!x-=L!x-=L!x-b!#}UT!w}$g02X5S3l!#d14p,1tfVO6Q!#<h-1JQ1LQ1QO2S3mQ3CQ3[g00Q@S3n!$Qg$Q!#<f%e!sj+O2S3oO2O7g02Y!#eA5g02ZES3pfW!t:4!#v/$KQ3!#xp%q!t@%Q3n!s9$!t:'!$Ls$Q3p!ua$7Q!uD7Q3pfX!uC53q!uC$!s~9e!s~1g00l4S3rQ1QQ!#zv$sQ2pQ24!v-&t!#zw$!sB$!s?&3!w8$!wX&000S3!$-f$!sY'vg00hlS3wg00l\S3x!t&%f1O3pB0000i252Ha!w{$5S3yQ3vQ3w!t6'!t'/!sF$zQ1Ei267__sat81pB2126i27!s7&2!s7$7S3{Q3w!z>$Zg00m@S3|O1g00mlS3}Q!s3&nLS3~Q1hf1O2S40g00njS41!zZ$g012ZS42g00olS43!s;'0WS44g0116S45Q45g011VS46g013>S4!$PZ$1:5S48!s1%53S49!w2$3O2S4:g013iS4;!s9$B!#|b,!$O2,2O!$Ma,4<!s/'=O2O3g01DQS4>Q!t/$!s+':Q!sx02Q!s\,?O2O3!sE'QO2S4@O3O4g015VS4AO7g017<Q!uY&Q46O2S4Bg017^f0f2g018PS4CQ2ag00^oS4DO2S4EQ1?!s9$18jf0f2O2Q4DO3dg019V!w?$4f1O3O4S4Fi284__ff!wb$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!$F#$!u,%?!s+$Jf0Q4=O2!}Y$!s3$?O2!uJ$!~s$12;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!};$4=O2S4G!t'%!s8%?O2S4H!vT&IO3g00TXS4J!w9$IQ1h!|z/f0!|q&!$My%J!wE%K!|y%g01LUS4L!#Hz'S4MO7i2>1z!u^$>f1Q4Gf0!}v24G!s{&4KQ4MO7p,3HspQ1!$,8$]!$]<$2S4NQ2i!$KO$32O2S4OO2S4Pp,3Htt!sT&!$&t-!s+&NO1S4Q!z&/RQ!$_},4S!sa'J!s=+g00PcS4T!te$!#5g%O2O2!$+w0!$+t'1Q2R!t-,!t4'UO2S4V!tf-3O1!st-S4WQ2i!s7+!$0]&!|828O1S4!$^D04YO2S4ZO2S4[O2S4\O2p,3Hmc!vO'4!$aP$2S4]Q2p!xV$2mc!tQ'O2S4^!tV0_O2p,5Hfr80g02[_!#Qj$!#6t&!#tz1!wF%2]O7Q1^Q4PQ!$/?+!$Ow&4`!tX$!#ub&!s=+a!sR$!$1b&2^O2!x>'p!$1^&4b!sG&36!sG0!$28,O2S4!uS$dO2S4eO2S4f!#@BIY!#@BbY!#@B<Y!#@B<Y!#@B<Y!#@B<Y!#@B<Y!#@B<Y!#@B<Y!#@B<Y!#@Ba!$'AT4PQ4f!yX$`Q4e!x-J]!x-c]!x-=]!x-=]!x-=]!x-=]!x-=]!x-=]!x-=]!x-=]!x-b!$'bT!w}&^Q4aQ4d!x-Ja!x-ca!x-=a!x-=a!x-=a!x-=a!x-=a!x-=a!x-=a!x-=a!x-bc!x-U!w}%^Q4bQ4c!x-Je!x-ce!x-=e!x-=e!x-=e!x-=e!x-=e!x-=e!x-=e!x-=e!x-bg!x-UbQ4cf5Q4ag02]1S4g!sq'!$e=%2B!$wa+2B!$w\$4hO2S4iO1!tZ$iQ24!u<&4iO2S4jO2Q2pQ4j!$IW,;O1S4kO2S4l!uW$!t6+h!t6'E!t6-E!t6&mO2S4n!t66nO2S4o!t6&oQ!s{3i!s{'H!s{-H!s{&pO2S4q!s{6qO2S4r!s{&r!s{4j!s{'K!s{-K!s{&sO2S4t!s{6tO2S4u!s{&u!s{4k!s{'M!s{-M!s{&vO2S4w!s{6wO2S4x!s{&x!s{4l!s{'!$~0,2!$~0$S4yO2S4z!s{6zO2S4{!s{&{!s{4m!s{'S!s{-S!s{&|O2S4}!s{6}O2S4~!s{&~!s{4n!s{'V!s{-V!s{%50O2S51!s{551O2S5!|5$pQ52!s{4o!s{'X!s{-X!s{&3O2S54!s{64O2S55!s{&5!s{+JQ1=!%$p+!s3$?Q1=f0Q1GQ1J!#El%2S56O1S57O3i2?1b!|p$?g01nIS58Q1h!sl%!so'Q56Q4C!s=%!}c%Q1GO2S59Q!#T:,Q3|O1Q!#T0%Q40Q!#St%Q42!#Q7+4Q45!s%$6Q47Q!#R<%!#RN%g01E8S5:Q!#RS-!t|%;O3S5<Q!s-%=O4Q4AO7Q4BQ4F!#Q/$!#P{$!#Pr$!#Pj1f0!uo$\f0!ss&>!s-$!#Pe-!vK$!#P[$!#PL$O8!wc%20Q2cO2!zd$O6!#4n%!s@'1RO2Q57O3p,3HdlQ24!v,%p-0!s%%!v6Ag00oHS5?!v;7g0126S5@!sB:66S5A!sB7f3O6S5BQ!s`9Q!s[:4O6!sX;!x&A!#W='!#Mw$5Cg014LS5DQ4:!wk'!tB:5O6S5EO7O7O7Q3OQ45O1!tS^2!{v$FQ5DQ5F!tI&S5G!saA5Fg01;;S5H!t~,S5IO7O8!yrAi2@4__p!#Wl$@i2A4__p!#:F$Ai2B4__p3!s4$B!xz01^f1Q1^f!#;[$!#R|'f0O2f!$X#%!~F-!uH$J!#_p$f1O!#^l0;!s+$@!s+$A!s+$Bf0Q4ZQ4VQ4S!#RF'!#U{$O5!{B/S5K!t6/!#ac$3o!%&U$5L!#3Y%L!$[D3!s%5;!#UT2O1O1S5MO1S5N!u#$,4Hlen!|$/!#32A!{u9!y/X!x|%!xG-OQ5BO7S5P!z-C5GQ5O!xtE!xl%!xJ+!vn%f0O2S5Qf!{v$RQ1^Q5J!s@&!s9$S!x57f0Q4_p,2mc!#Wy$O3S5T!#4>/!y//6O2!s1$6Q1BQ2}O1S5UO2S5VO2g02^7!x;%f!%:>&hg02_L!xP&2S5WQ26O3S5XeQ5XQ1sg02`^S5YQ1V!$'IGf1f0O;S5Z!um$h!tY$^!uS%[!{<$Jf2Q2BO2S5\!#]Z&5]g02b>!$+QJHLbf6f5f3g02cHS5^Q3af2O2S5_f!#6c6!s%/2@Q3|g01?6S5`g01?bS5a!#9T$@KS5b!{T$aO2S5cQ!s?$Q!s:&^O2S5d!s4'ZO2S5eO3S5fO3g01A4S5gO2S5!t0&Q!s/]!{d%O3S5iO3S5j!#GW-!{z'g01A`S5k!tn$!s+,g01B>S5l!zr$f2Q!#iY$5O2S5mO4S5nf5Q!sD&O4f1!sa&!sL%3O2S5of5!s;0!y$$p!s\/S5qO4S5rO4S5s!}NC!}7A!#=`$!#j?$!t7$t!#=X%u!}P0!}E,!#;R92dES5v!#8iU8!tO-OO2S5w!s4'7O2S5xO3S5yQ5DQ5u!#?:'!uH@t!sS$w!sS&O7S5z!u4BQ!u/dHO2S5{!#lr21!#fm0!$kQ+!#7-+|O2S5}O3S5~!uZU{!#65&60O7S61!u]D!#7HV;!t9$t!t9+2!#>l:7O6S63!yAD!w3X!v<&w!v<Iy!v<0O7S64!v9xF!tc1!v6:8O6S65!v6F!tQ]!xw,!#Dn;9O6S67!tTE!t=DHQ5x!t=+8!su,OO8!s$1!#B}BC4__x!#Bo$Ci2D4__x!#Bo$Di2E4__x4!s4$Ei2F4__x5!s4$F!#=g%B012A!#CE6!#9\-iQ2\f2!#Jp$69f0O2!#l1%1Jf5f2O2Q2\f3!sF&:O2Q2if3f5O2O2S6;!sR-Q!}^$6<Q2\f4!sV&=!sV%4!sV'>!#><&]f5O2f8!t;/7!sg&?!s=$!s:%8f5O2S6@f7!sf%A!#@,+9O2S6Bf;!#?8$6Bf!t:$pQ24f8O2S6C!sN&!s3$D!#~;-!s+J!#@c&C!s+$D!s+$E!s+$F!#F27!$|['!u>&E!#u<$6FQ37Q4O!#q>,1S!#pD%3PBLf5f3fGfHfZp+01Pp+01Tp+01Xp,4HPBLO@!#Av-Q4Jg01GhS6GQ3aQ6G!vG&4g02diS6Hf0O1O2S6IQ4lO2i2G1n!xp$G!#?TFQ5`!#?10_O2S6JQ5fO3Q5gO2S6K!sP&6K!#>>,6L!#>/+Q!#<[a!#~j12BO2S6MO3S6N!#6c/!#30Y63!#9+Eg01:XS6O!tX$@Q10Q30!u_%P!~4+Q!tQE!#6P[65!#7cF!t[+!v']7!#9HF!uk-R!ukF!#5E+!t&@!x=%!w&,<O3S6S!uH'!#5yK!#5q$!#5i$!#5a$!#5YV1Jf0!z%&Tf!#Qt$f6Q2if3!}{&U!#4X'6<f6!#4N'6f3O2S6V!#56$Q1^f!#4|'f4O2S6W!sf$!sA%;!se$?!sx&X!#4]'6O2S6Y!sx'!tU$!}s$!#4VzyQ35Q4N!#4?=2!#4;;>!#4;/!u%%3Q6HQ3aO1S6ZO2S6[!u4$eg01_7S6\Q1qQ5_O2S6]g02eIS6!#Lt'6_O6Q4JQ!#4{'!$#D&f4!w%%6I!$#A&!#4s-Q!#4jG`O2S6!s:2]O2S6aQ5eO3!#5$'b!#5$&b!so36J!s/'a!sg'!$QV$O2S6cO3S6dO3S6e!so&f!sf4!tL+d!tU1\O2S6g!s:1[O2S6h!ti$S6i!#M[%5gO2!tm'f!s/4!u0/!#72&!s$1!#7;+!#N?2!#M>&f5Q5mO4f2Q5pO4S6j!#N''!#My$!#Md&O4!#7|f!#J#$!%hi%2S6kQ!#8%$lQ5D!sD'NO2S6m!#84I!#4m@:!wL$m!#Nk$6nQ5DQ6k!#96J!#L][5wQ5tO3S6o!t?$n!#H^G6m!#GN/S6p!tq~Q4:Q5}O3S6q!tqT!#\v+6rO7S6s!ttw!tf%!#L9I!w-%!tf+!#I5h!#O2+t!su,!u@\!z4,!sSAl!u@2!#;NdQ!#;371!#;3%uf3!#6g%=f2!#H[-6!#7$$\f5!#I@%v!#I@$5!#:L$wO2S6x!sU,3!#Fr%yQ2\f6!sY&z!sY%6!#g9$S6{!sV,4!sV&|!#Ib/!t%$}f4O2!#;b'7O2S6~!tf-!s_%70!s@$71!#<\&!uF$f6O2!#;}ff0!#;b,!#;^,p,1Sf2!#H}$!#;f$!#;\%;!#;\/!#>f%E!vz+[!#:c$S72O2e!#;&+3O2Q!s9%6]Q!#;Q936!#;Q+!$;K/!#;VM6`!#I7,73!#:D;6a!s/'g!#;h%S74!s^+5!s^&!sg+!sp6J!#;6+6c!#<Q+76!sY'!s/+5!s8-!#:YG!#:7$o!#9}n!%Kw%2S77!#9}$78!}b$!#9rg!#9d$77!#9d~!#7q&6kO3S79!#7q06r!#;&~5w!#97$7:!tD2pO7S7;!tGw!t9%!#eC+!sSA9!#97/!#8bg!#>y5!u=W9!y/1!sSA8!#8_~!#8_&5\!#8U,3!#8U-2f3O2S7<Q!#8N+!#L=$!#5:%?Q!#84+7O2S7=O2S7>!sg,8!#7V%?!#4u&1J!#[T$S7@f8!sq$6Y!#9m-!sl$A!#8e-!#8%q!#L\'f5!#7~$!#6U'!#8%K36!#8%+!#7;/!#7p9;p,1Ff4Q!#Z<%!#`O$Gg02fY!$MO+f3Q6ZfN!#7x/!#yV2!#oW-2O2S7Bf1!#oW,7C!#oM`<!#@9/S7D!{O+7D!z,I!yj->f!%Y}%2\f1!#>P$7E!u+%F!wp5f0f5!w\%3O3!#Pr22^f3O2e!v9@!urb!#W4%!~@4!s[F!#5g%!#K2$kQ5;O3!s'$!}j'!vWR6T!vW'6uQ1JQ69!$1\$2!vS7!{/&f2!vS56[Q56O2eO8!zS'ODi2H3Hb!#>z$Hi2I3Hb!$+%$Ii2J1v!s1$J!s+$?i2K2HM!s2$Ki2L2s0!s2$Li2M1!s=%MQ1sQ5YQ!#|-'5[Q5]!#|kJg02ghS7Gf6Q1Gf3O1Q5_O3f5O;!~'4J!s+$?!s8-L!s+$MQ1>Q1s!$E~327!$E~7?Q1sf1Q7G!s%;!sY'!$8n&!#tQ'2G!#t8%7HO2S7IO1S7JQ5^Q3a!$D5-28!$F]%S7KO2O3!sp,4kO2S7LO1S7M!s^9F!s^%N!s^1!#u{-2|O1S7OO1S7P!t[%QO2S7RO1S7S!s{9I!s{%T!s{8X!sk%UO2S7VO1S7W!sk9L!sk%X!sk13<O2S7YO1S7Z!s^9N!s^%[!tK5:O1S7\O2S7]O1S7^!sf9Q!sf%_!sf12XO2S7`O1S7a!s^9T!s^%b!s^2lO2S7cO1S7d!s^9W!s^%e!s^2BO2S7fO1S7g!s^9Y!s^%hO2O3O3Q4JQ1s!y{E!yV89!yV&!tQ$!y@89!y@&!sH%S!sH9I!sH,W!sH9L!sH,Z!sH9N!sH,^!sH9Q!sH,a!sH9T!sH,d!sH9W!sH,g!sH9Y!sH'S7i!~J8:!~J2!%:Z&4Q!&<D'O3Q23f5Q24Q!&;n%Q26!s4$9Q2;O7!$@\'f6Q!&:o,!$Ni/1@f9f1O2S7j!tk&?!s5%k!$Nu0S7l!$SSH2!%3Gb2!%3G<2!%3G<2!%3G<2!%3G<2!%3G<2!%3G<2!%3G<2!%3G<2!%3Ga2B!w_%m!$SVDi2N2R'!s4$N!#E36i2O3Hms!sg$O!#;:&!x639!z?:3Q1~Q7i!z@-4!z@F5!z@?8f1O2!u\&>!$V14g01kRS7n!z<G?!z<c!&:7&S7o!sD9!#:p%p!sD9!#:9%q!sD9!#9j%r!sD9!#9P%s!sD9!#9-%t!sD9!#8l%u!sD9!#8R%v!sD9!#88%w!zW[!&:mNNf7Q7n!x/>>!z5:8!#5N/!x@,3f8!z=>!&I^,8!z@0!xo=>!#4,<>!#4,<>!#4,<>!#4,<>!#4,<>!#4,<>!#4,<>!#4,<>!#4,X1@f:!}U-@!#43$x!x]C!#>hY=!}4+yO2S7zO3S7{!#>q8=!}A+|O2S7}O3S7~!#>z8=!}N'80O2S81O3S82!#?'8=!}['83O2S84O3S85!#?48=!}h'86O2S87O3S88!#?=8=!}u'89O2S8:O3S8;!#?F8=!~&'8<O2S8=O3S8>!#?O8=!~7'8?O2S8@O3S8A!#?X8=!~D'8BO2S8CO3S8Dg00hQS8E!};5=!};1S8F!}>+7Q1~Q8D!}?/1Q8DQ8D!%%S$3S8G!}O&7!}O<S8H!}R07!}R/S8I!}U%Q8D!{-&7y!s/'|!s/&8!}q'83!s/'6!s/'9!s/'<!s/'?!s/'B!{d,S8JO3S8KO3S8LO3S8MO3S8NO3S8OO3S8PO3S8QO3S8RO2S8!%&+$[!tb$!$~7%8TQ7lO2S8UO2S8VO2S8WO2S8XO2f3Q8EQ8GQ8XQ8E!#PJJ!vc+;!v<$!&^|&Q3Jg02hjS8Y!w0%O3S8ZO2f8Q8A!%S0$8Q8>!s0+;!s0+8!s0+5!s0+2!s0'7~!s0+{!s0&!%%T&2dsp+026Q7IQ7y!$a:d!#Yx$!#VO%<!$4p%7HO2S8[O3S8\!#ak'!$a#B2iQ5>Q1JQ5>!sg&]O2!#V:$!$`v7!$cFe!u+$8\!#ji$8^!#f'1!u#F1JQ8]!#N0$8_f0!t~@O7Q7LQ7|!w:z4kO2S8`O3S8a!w:X!sg%b!w:~!w:-a!w:&c!w:Yb!w:&d!w:FRQ80!{N{QO2S8eO3S8f!{NY!sg$g!w:~!w:-f!w:&h!w:Yg!w:&i!w:FVQ83!w:{UO2S8jO3S8k!w:Y!sg$l!w:~!w:-!$2L%8m!w:Yl!w:&n!w:FYQ86!w:z3<O2S8oO3S8p!w:X!sg%q!w:~!w:-p!w:&r!w:Yq!w:&s!w:F]Q89!{N{\O2S8tO3S8u!{NY!sg$v!w:~!w:-u!w:&w!w:Yv!w:&x!w:F`Q8<!w:z2XO2S8yO3S8z!w:X!sg%{!w:~!w:-z!w:&|!w:Y{!w:&}!w:FcQ8?!w:{lO2S8~O3S90!w:YlO2S91!w:~!w:,90!w:%92!w:X9!$9{%93!w:FfQ8B!w:t!u4%4!w/Y!u1$5!w/~!w/-4!ty&6!w/Y!%8P$S97!w/E8E!#NN,8Zp+027g02j?Q8YQ8DO2O4O4Q8EQ8HQ8Wf2!s1$IQ8Vf1!s1$SQ8UQ8E!%xZ$Q8DQ7IQ3aQ7yO5Q!%xq&!s=$L!s=$|O5S98!s@1RQ3aQ80O5S99!s@1V!s@$3O5S9:!s@1Y!s@$6O5S9;!s@1]!s@$9O5S9<!s@1`!s@$<O5S9=!s@1c!s@$?O5S9>!s@1f!s@$BO5S9?g02kKQ!$0V%^Q5QQ2pf0Q4!}8$@O!#[g$4S9AQ8RO3S9!wI$CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2g02klS9J!t@$A!v]+!{h$CQ!s>&>!s>-cQ8@!s>';!s>-`Q8=!s>'8!s>-]Q8:!s>'5!s>-YQ87!s>'2!s>-VQ84!s>&7~!s>-RQ81!s>'{!s>-LQ7}g02m:S9K!#^A&I!sF,!{yd8\Q4>Q!#SQM1?!s]$]Q8]!%5A?!ti%!%'`~!%'`4;!~/0S9L!%'`$9M!$-?H!$o@$!v&+S9N!%'qV]f0O2S9Of1O2S9P!s:$4Q1JQ7E!#Vz$9QO2S9R!$-?3@f0Q4O!vi$!%`A$O3S9S!vr/S9T!vuy5B!#67A!$?~$!$c@'9UO7S9V!vuI!#XK$!$bk,!vrPf1Q2if0!$`u$9WO2S9X!#70&Q!$`l5!vl0N!vl2Y!vl1Z!so&7IQ6ZO2S9!$_R%S9\O8Q9TQ9\!w6b!z9R!#YT&S9]!vEP!y}24kO2S9^O2S9_!v75Q!yk3`!$<N/!v1&L!$<N&2S9a!w%&!$o_/!v/Z!yKKc!yK]!y7,^!y7?Q!x}3b!ur-!x}$c!x}'dQ!$eO$7}O2S9eQ6^Q!#<^$2S9f!$Px79[Q7LO2S9g!s4$aQ7IO!$Pv5!v_?!$G4U!|y%!#`3,!w%E!#5E'!#8KF!uR%8_Q8bO2!s1$dQ8!$<=&!#8X<9Q!u}&c!u}&eQ9eQ9fO6O=!|u~!|u<!#_7&S9h!|u_7QO2S9iO2S9j!|uFk!|u7R!|u-l!|u~!|u;h!|ugi!|uPm!ur-!|u$n!|u'o!|u&8!v,$p!|u&80O2S9qO6S9r!|x:RO2S9s!s4$l!|x~!|x5f!|xIh!|x^g!|x&i!|xJ!u}%n!|x,pQ9q!|x~!|x@!$Ll'9t!|x`UO2S9uO2S9v!|xFw!|x7V!|x-x!|x~!|x;m!|xgu!|xPy!ur-!|x$z!|x'{!|x'4O2S9|!|x'3O2S9}O6S9~!|x:VO2S:0!s4$x!|x~!|x5!$laH!w+%!|xZl!|x&n!|xI!u}&z!|x,|Q9}!|x~!|x@!#j[&S:1!|x_3<O2S:2O2S:3!|xE:4!|x7Y!|x,:5!|x~!|x;r!|xf:2!|xO:6!ur-ZO2S:7!|x&:8!|x'7O2S:9!|x'6O2S::O6S:;!|x:YO2S:<Q2iQ:5!|x~!|x5p!|xIr!|x^q!|x&s!|xJ!u}%7!|x+:9Q::!|x~!|x@!#pA&S:=!#:r_\O2S:>O2S:?!|xF@!|x7]!|x-A!|x~!|x;w!|xg>!|xPB!ur-!|x$C!|x'D!|x':O2S:E!|x'9O2S:FO6S:G!|x:]O2S:H!yy$A!|x~!|x5!%S@H!w+%!|xZ!$n#$Q8x!|xJ!u}%C!|x,EQ:F!|x~!|x@!#v#&S:I!|x_2XO2S:JO2S:K!|xFL!|x7`!|x-M!|x~!|x;|!|xgJ!|xPN!ur-!|x$O!|x'P!|x'=O2S:Q!|x'<O2S:RO6S:S!|x:`O2S:T!yy$M!|x~!|x5z!|xI|!|x^{!|x&}!|xJ!u}%O!|x,QQ:R!|x~!|x?!#{e'S:U!|x`lO2S:VO2S:W!|xFX!|x7c!|x-Y!|x~!|x:!#|m$!|xcV!|xPZ!ur-!|x$!#hV&:\!|x'@O2S:]!|x'?O2S:^O6S:_!|x:cO2S:`!yy$Y!|x~!|x4!$&G,!w+E!|xY9!$ww%93!|xJ!u}%[!|x,]Q:^!|x~!|x@!$%V&S:a!|x`BO2S:bO2S:c!|xFd!|x7f!|x-e!|x~!|x;6!|xgb!|xPf!ur-!|x$g!|x'h!|x'CO2S:i!|x'!w,$jO6S:k!|x:fO2S:l!yy$e!|x~!|x54!|xI6!|x^5!|x&7!|xJ!u}%g!|x,iQ:j!|x$8EQ98Q9IQ!$&j+!$-2%!$&j3!s>+!$&j1!s>+!$&j1!s>+!$&j1!s>+!$&j1!s>+!$&j1!s>+!$&j$KQ7{Q7L!s>,!x=G!w~AaQ4>Q!$RaM!$&J%bQ8b!$&J@9`Q9dO8!s-%Q9kQ!#jH8c!#jH$:mQ!#jH%L!zl~!zl+!#sm$!#jHOa!zlUd!#jH/b!zlG!u}%n!u}&!#jH/!vf%wQ!#d68c!#d6%nQ!#d6%!vf~!vf3!#d6O!vfY!#d6,!vfH!u}%z!vf,!#d6+!vf$:4Q!#]|8c!#]|%oQ!#]|%!vf~!vf3!#]|O!vfY!#]|,!vfH!u}%7!vf+!#]|,!vf%@Q!#Wj8c!#Wj%pQ!#Wj%!vf~!vf3!#WjO!vfY!#Wj,!vfH!u}%C!vf,!#Wj+!vf%LQ!#QX8c!#QX%qQ!#QX%!vf~!vf3!#QXO!vfY!#QX,!vfH!u}%O!vf,!#QX+!vf%XQ!#KF8c!#KF%rQ!#KF%!vf~!vf2!#KFP!vfX!#KF-!vfH!u}%[!vf,!#KF+!vf%dQ!#E48c!#E4%sQ!#E4%!vf~!vf3!#E4O!vfY!#E4,!vfH!u}%g!vf,!#E4/9Q9H!#E4,!$K~%!#E43!s>+!#E41!s>+!#E41!s>+!#E41!s>+!#E41!s>+!#E4$KQ7~Q7R!s>,!#DtdfQ4>Q!$lCM!#Dt%gQ8g!#DtAkQ9oO8!s-%!#A4<n!#A4%tQ!#A4%R!zT~!zT+h!#A4Tf!zTUi!#A4/g!zTG!u}%z!u}&!#A4/!vf$!#A4;n!#A4%uQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}%7!vf+!#A4,!vf%!#A4:n!#A4%vQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}%C!vf,!#A4+!vf%!#A4:n!#A4%wQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}%O!vf,!#A4+!vf%!#A4:n!#A4%xQ!#A4%!vf~!vf2!#A4P!vfX!#A4-!vfH!u}%[!vf,!#A4+!vf%!#A4:n!#A4%yQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}%g!vf,!#A4/:Q9G!#A4,!$er%!#A43!s>+!#A41!s>+!#A41!s>+!#A41!s>+!#A4$KQ82Q7V!s>,!#@tdkQ4>Q!%%}M!#@t%lQ8l!#@tAwQ9{O8!s-%!#=4<z!#=4%zQ!#=4%V!z<~!z<+m!#=4Tk!z<Un!#=4/l!z<G!u}%7!u}&!#=4/!vf%!#=4:z!#=4%{Q!#=4%!vf~!vf3!#=4O!vfY!#=4,!vfH!u}%C!vf,!#=4+!vf%!#=4:z!#=4%|Q!#=4%!vf~!vf3!#=4O!vfY!#=4,!vfH!u}%O!vf,!#=4+!vf%!#=4:z!#=4%}Q!#=4%!vf~!vf2!#=4P!vfX!#=4-!vfH!u}%[!vf,!#=4+!vf%!#=4:z!#=4%~Q!#=4%!vf~!vf3!#=4O!vfY!#=4,!vfH!u}%g!vf,!#=4/;Q9F!#=4,!${f%!#=43!s>+!#=41!s>+!#=41!s>+!#=4$KQ85Q7Y!s>,!#<tdpQ4>Q!%;_M!#<t%qQ8q!#<t@:4Q:8O8!s-%!#94;:7!#94$;0Q!#94%Y!y|~!y|+r!#94Tp!y|Us!#94/q!y|F!u}&C!u}&!#94-!vf&!#949:7!#94$;1Q!#94%!vf~!vf3!#94O!vfY!#94,!vfH!u}%O!vf,!#94'!vf&!#949:7!#94$;!t=$:Y!vf~!vf4!#94P!vfX!#94-!vfH!u}%[!vf,!#94'!vf&!#949:7!#94$;3Q!#94%!vf~!vf3!#94O!vfY!#94,!vfH!u}%g!vf,!#94/<Q9E!#94,!%5Z%!#943!s>+!#941!s>+!#94$KQ88Q7]!s>,!#8tduQ4>Q!%IAM!#8t%vQ8v!#8tA@Q:DO!#8n$D!#54<C!#54%4!#54&]!yd~!yd+w!#54Tu!ydUx!#54/v!ydG4!#54&]!#543!vf%!#54:C!#54%5!#54&!vf~!vf2!#54P!vfX!#54-!vfH5!#54&]!#543!vf%!#54:C!#54%6!#54&!vf~!vf3!#54O!vfY!#54,!vfH6!#54&]!#546=Q9D!#54,!%CN%!#543!s>+!#54$KQ8;Q7`!s>,!#4tdzQ4>Q!%R{M!#4t%{Q8{!#4tALQ:PO!#B|$P!}4=O!}4&7!}4'`!yL~!yL+|!}4Uz!yLU}!}40{!yLG7!}4'`!}44!vf%!}4;O!}4&8!}4'!vf~!vf3!}4P!vfY!}4-!vfH8!}4'`!}47>Q9C!}4-!%MB%!}4'K!}1$c!s>,!|td90Q4>Q!%X]M!|t%91Q91!|tBXQ:\O!#I2$\!y4=!$N0%;9!y4'c!y4~!y4'!|G%!y4P!vA+!y4M93!y4/91!y4G9!y4'c!y47?Q9B!xt$AQ7f!%S6'!xtf4!xt$4!xtS5Q95!xtBdQ:hO8g00U6S;:!s\$AQ7yQ8QQ8EQ!$XQ$7yO2Q2pQ7yQ4lO2!uF%!$WV[!'T#-O!$W+HS;;!t=&5RQ5S!$Vw4S;<f0Q2p!&/5/?Q4hO2O2S;=!u-%7ofG!&V%1!uAb!%N]\H!$Z$+S;>!&Yj,;>!v2K?!u-&1^f1Q9@!wj$f1!$Z99S;@!'<T$24Q;=!v'8O4Q!xp,|Q8P!xp-|!xp&|!xp-Q;;Q!w>:m!w>%!${j$Q7pfF!w>7Q;?Q!te/A!sR8!te/80Q8O!te,80!te%80!teIp!te%B!te&qfE!teGB!sR8!te03Q8N!te-3!te&3!teIs!te%!$|H$Q7rfD!teGC!sR8!te06Q8M!te-6!te&6!teIv!te%D!te&sfC!teGD!sR8!te09Q8L!te-9!te&9!teIy!te%E!te&tfB!teGE!sR8!te0<Q8K!te-<!te&<!teI|!te%F!te&ufA!teGF!sR8!te0?Q8J!te-?!te&?!teH50!te%G!te&vf@!teGG!sR8!te0!&;k'!tj-B!tj&B!tjI!'%P$;H!tj&wf?!tjGH!sR8O4g00e[S;I!to%O2O6!s$44!s$3Q8SeQ8EQ8TQ7lg02nZS;JQ8A!&=T$Q7gQ8CQ;JQ8>!s8'dQ8@!s8$;!s8'aQ8=!s8$8!s8'^Q8:!s8$5!s8'ZQ87!s8$2!s8'WQ84Q;JQ7~!s8'SQ81!s8${!s8'MQ7}Q;J!%gn%!s;&JQ7zfL!uS5f0!uS3i2P3HfrpB012Pi2Q2Q!&ie$Qi2R3HRg!s3$!,f]$Of2f0f1O7i2S1H!s9$S!s?%!s+$!&ii$3!&h@=!xG%z!'zY&<Q1zO2dO3Q1=eS;K!&Nj6!,s>'}!s\-}!'{7$;LQ1=e!,rv&;M!&i8N!&hk9!#>J$!&b;<8!#:T%!&b;<8!#97%!&b;<8!#7r%!&b;<8!#6U%!&b;<8!#58%!&b;<8!#3s%!&b;<8!~V&!&b;<8!}4&O!&f6$23f3Q!&S#<TQ2`Q1?Q2aQ!,nP-RQ!-&,%2fO3S;N!&Hy,f1O2S;O!t<&=!&UR4!&a^I>Q!yS1!xy%!&ZH0!tD+1Q!-&8,Q!&Tk>!x{%!sA9m!sA=p!sA=s!sA=v!sA=y!sA=|!sA<!xJ%!sA9!xC$Q!&TkG!wv+2hQ!&TYD!s-&!&a`7!s+212M!s+$3g00RS!yb%O2g00S5S;P!#Kb%!s<%3S;Qg00BV!sL'S;RO2Q;RQ2aQ;PQ;Q!#3z:<!&`Q5S;S!#3,'8DO3S;T!{@;7Q!&yi%ag00SXS;U!s7%O2S;Vf5g00T8S;W!sL&1!+Y{'2Q!+P^+S;X!+Q-&!,ZY$;YO4S;ZQ!s^/2|O1S;[Q3CO4S;\n010!s#$20000S;]O3Q!-#d';]O3!&d=-4!&RO/;^!&Yi/;OQ!&fd2S;_!|eJ!,rV1S;`!v_&a!|k-3f1!vX@Q;Vf:Q;ZQ!uM5b!uM0b!uM%!&e&AC!&_9<C!&_9<C!&_9<C!&_9<C!&_9<C!&_9<C!&_9<C!&_9<C!&l@aE!#6J$c!}X7S;d!}[c!yH?8F!y,&e!y,R4!y,9f!y,0f!y,68R!v';!&sr2!uw'g!uw63O2i2T3FIN!sR$Tf1!#3P+;SQ!~uE;ZO3S;h!t{-!s7$iO7Q;^Q!|u;!|LE;hQ;iO7S;jQ!x$f;:g00UWS;kg00V_S;!+l`+g00WeS;mp+02;g00Xi!wc$@Q1hp,1S!ze&!,+p'!zt&!,-c&!s6'j!s611L!sh'2mc!sJ'4!s/a^!sA7!|7<!s$0S;ng00ZFS;oO3S;pg00[MS;qg00\cS;rO4S;sO3S;tg00]gS;uQ2fg02oeg00aIS;vQ!,2:9!s%daO1S;wO1S;xO1S;yO1S;zO1S;{O1S;|O1S;}O1S;~O1S<0O1S<1O1S<2O1S<3O1S<4O1S<5O1S<6O1S<7O1S<8O1S<9O1S<:O1S<;O1S<<O1S<=O1S<>O1S<?O1S<@O1S<AO1S<BO1S<CO1S<DO1S<Eg00cOS<FQ24O1O4S<GQ2@Q;kg030Wg031_S<HQ;vQ!s[%IQ1QQ3CO3S<JQ!s?%!uh;!t/%KO1S<LO1S<MO1S<NO1S<OO1S<PO1S<QO1S<RO1S<SQ2B!&dL$<TO2S<U!tU+2eQ!tE&[g033mQ3ZQ!t~'2S<VO4S<W!sT%Q;uQ4Dg00_OS<XQ<VQ!uO-YQ2ZQ;kO1O3S<ZO3S<[O3S<\!#QJ-Q!+5s0S<]Q2ig00dWS<^Q;s!tG/_Q!s9&EO2O2eQ!|y-!s=$GO4eS<`Q;:!th$tQ<UQ<[!t<%!#`5&!s%4!'Og%!s/5!'d$'!+3b%g01B\S<!s1&CEQ1hQ3CO2S<bQ6`O3S<!+43&!sJ$Q<bQ6JO3S<dQ6d!|;%!'PZ$<e!t1&!s/>!'g01;wO2S<f!t`2Q6gQ6h!t%0gQ5i!}W1!#dx'!'dh/p!+3w'6O2S<h!+3h,5mf3!'C,/7O2S<if7!'C,,<jO4O4S<k!#esC!#n7U!&F[%{Q6mO3S<lQ5D!'@&%77!'d6$<m!#nSG77Q!++O1<n!#im+!u#m!'^_$!tcP!'L~,S<o!tcD!++a\x!tcH!w9&xQ5CO3!'as/O7S<p!tnw!&i\%RO!%PJ$!%{;'<q!suY!u8$6kg01CnS<r!t1,!}Z%sQ5t!|6%D!tI'UO2S<!'dS'<uQ6!+L01!y8s!+16+<v!sVA<!'dt2!tcC!xyDH!'[[6!}S\79Q<sO3S<!&[f$!s:$<mQ6M!'JR'!slG<!'o=$!si,79Q4@O3S<!zt'!'V+$S<y!'V/`i2U4__x6!s4$Ui2V4__x7!s4$V!s+$@!#8m;!#zD$1Jf6f5O2Q69O2Q2if!'T|%!sE,1!'U|$<zQ!+3$+1!sI$1!+1e&5O2S<{Q2pQ1Jf!-\<,!sq%S<|!sQ&4Rf4!s^+1Jf4Q4TQ3C!#7-$}O2!zx$f:!tN-6|f!tC%Q1Jf:f9O2!'hP/:O2S<!'hP+Q7A!{{$Q!+YA$8!'R8$=!'~|$!sm'Q=!+YY$!sV&1!'Ab%!#G?C!#GE&!#uH$!'}g:U!s+$V!s+$@f0Q4[!+}:1!+RT,2mcp,2sp!,$i'p,1SfGfHfXfY!'X7/!'}p0!ue+!#>s%IO2S=1!up+!s<&SO2S=2!uq22!uq+=1!uq+S=3!#?Y4UO4S=4e!#?Y,WQ<Zg0355!,OJ,m!,%Z+3oQ24Q3mf]Q5K!#A?%!#?o%!#{@1!'Ue,!#32@x!+_\'Q<xQ!#5Q$<sQ5FO3!}E-!|FE!{['!,0;%Q1Jf0!'2n$QO2S=5!v-$5!zK%Q2!yw$O3!x[/f0!wj0O2!#m2/:Q1oQ3}!,x/$=6Q=6Q!#an%pQ=6O1S=7g036KS=8!,:v,GQ3mO1Q3[O4g037KS=9Q=6f0O2S=:O!+Rt'37mS=;f0O1Q;qQ3Z!#]^$=<O3O2i2W2bs!uZ$WO2eQ1oQ!tM/=7Q!t@2!y4&m!#]y$;pQ;qQ;rO4S==!y]$!y%%!tc%Q!tT,Q!tO&<^Q==Q<VO2O3!#Pa%W!#F,6WO4eS=>!yR-!#GW'!y/0!#F+4!+9y'!#DU&g025IS=!+Ux%62!sQ$5!'m3&=@!#E`$=A!#Df%!sO$Q=@Q5dO3!+'6$=B!#Dr&=C!t'&!s/+!+;8/!sA1!sJY5!'qf7!s/%hQ6cO3S=D!#FT+=E!sp'!s/+CQ6LO3!s$?!#Fv8nf6!+S[55of6!#G@+!s1'<h!sS/S=FO4S=GO4O4S=H!#FwB!#;E@9!wg$UO2S=IQ4>!+cn,=J!#>%_!+kI$=I!su+K!#@]C!+RTC!+P?D!+=|D!+;YJ!u6%!v,-LO!+;Nh!#h%%!s%1?Q1hf5!#iz$=M!s6&1f6O3S=N!#<J&VQ!+I:+!#=@$=O!sB&70!'ml$6wO2S=PQ6AQ6Y!sm&!#jy%=Q!#;yjf0Q26!+:P:Q5Wf3f9!'lj3<!#;Y/!#4U%<!ti&Re!s8&!#;R%VO2Q<_O3S=S!#4\4YO4eQ;I!#4Y$O2S=T!#{;&g00f<S=U!sV0!#Ut$<GQ<\O3O4S=VeQ=Vg00gCS=W!sl$!t/-==O3S=X!s\'Y!s/'!#Vd&!#WC&Q<G!#VR+O3O3S=YO3S=Zf0O4Q!tQ/==Q=ZO4S=[eQ=[Q8E!#l@'p!'A+$!-e`$D!-e`$=\O2S=]Q!-{H-^!sX9I!sX&^O2S=_Q1MO3S=`!sU<!-j1%=aO2S=b!-zR-S=c!s\52cO2S=dQ57O3S=eQ3!yp$fO2S=gO2!#:/$8EQ=`Q=gp+02;!s4$cQ=fp+02:!s4$eQ3wf<Q1E!$&?'!t5+!uY$!#:{+=!#:{/hQ;vQ<?O1S=iO2!u{1=_!s_&=hQ<I!sD4b!sD-E!sD4d!sD+g00`AS=jQ<SQ<FQ2]!#:>$k!sY&3w!#BI$O2S=leQ=leg00iHQ=h!v<&@Q;UQ1hg00jPS=mO2S=n!#rH%=mQ1DQ=iO4Q2@Q!s=0IQ<I!s=6PQ<E!s=6QQ=kO4Q2ZQ=n!#d-+S=oO3S=peS=qQ=p!yg$^Q2yQ2pp!-M66!s%~!s%H5M!+a{2!s$qS=rO1S=sO2S=!~m$u!x_$^Q35Q2!,F'+Q!sH%vO2S=w!sH&2uQ2p!#i^,!sI%xO2S=y!sI'k!sI$!-_r-4XO1S=zO2S={O2S=|!sQ'iQ24Q1LO2S=}Q2pQ1L!sx&~O2S>0!sM&4]!wp$!,I|&!vH+1Q11!'p+'!uQ&>1O2S>2O2S>!{,%!+rW$pQ24Q!sB%4O2S>5!sB32lO2S>6O2S>7!sB35NO2S>8O2S>9!sB3!t_3!,Ul->:O2S>;O2S><Q1^Q!sd%!s2%!sj0DO2S>=O2S>>!v802^O2S>?!sM$^!v8%>@O2S>A!so,!ta+!sY$g00kXS>BQ1hQ3ZQ;oQ24O4S>CO2S>DQ2pQ>C!u&&=r!ts%EO2S>FO2S>G!tK0!sk&!+JQ$!sp,HO2S>I!sp$HQ!sc%JO2S>K!sc7[!s^,LO2S>M!s^$L!s^&!vu$O!s^7\!s^,PO2S>Q!s^$P!s^&RO2S>S!s^7]!s^,TO2S>U!s^$T!s^&VO2S>W!s^7^!s^,XO2S>Y!s^$X!s^&ZO2S>[!s^7_!s^,\O2S>]!s^$\!s^&!x+$_!s^7`!s^,`O2S>a!s^$`!s^&bO2S>c!s^7a!s^,dO2S>e!s^$d!s^&fO2S>g!s^6;w!s^,hO2S>i!s^$h!s^&jO2S>k!#:N$>!{n$mO2S>nO2S>oO2S>pO2S>qO2S>rO2S>!zF$tO2S>uO2S>vO2S>!sb$xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4O2S?5Q8EQ2yQ=t!$@E16!-`|$+01[!$@+6!$PJ~!$PJ6!+G8%!&x%'?6!+'6J!$Q+$!#cG$!~&$?!+6D&S?8!&+<O!&x4%Q1Jf0Q5|O2!+ZE&2pf!#7:$!#Eq3@f0Q2y!vh:O4S?9Q8EQ=wQ?4Q8EQ35Q=v!wO237!#F@++01W!sj1S?:!wW+!+]?5!#PK2!#PB'c!#Qz$?;O3S?<!#PC$?=!sV&?=!xG'O3O3S?>!#P$77Bf4!#P$84!#P$+!sH-O!+UeE!+vh[!+qR96O6Q!+eKF!+fvY!#\1$4:Q5x!#ek$!z_-?!tD]5Q!+dbQ?8O8S?@!#O[_!+c}E!#OE%y!#fR,!$<g$1^f5Q6U!s0%7Q2iQ7<!+cJ,!#O`&!|=+!#fZ%Q2pf5!|G1!#ORT!+c0:!#OU2!+=G'Kf]!|W$!}H$!#O\7!':K$=yQ?3Q8EQ2uQ=x!$O<2v!-yf,+01_!}M3A!#|3;!}J2!#zB5!+ax,?;!#Z<'!}Z%B!~24!+MV,!#[W'!s]%S?C!s^+D!~:'D!sg3!#{v%xO2S?E!tc36aQ?<O3S?F!tR-G!si3!s^+!+O}+J!s^$!s[-H!tO<!tD/?CO!+cI1!sM8!t3,;!t3-!#4d-O!#]oB7Bf5Q5q!#4h05!#}h+!,23-?IO4S?J!#4nD!#}S_5xO3S?KQ!,-+/60O7S?L!#vav!#4l%!+R6$CO2S?M!+N^$?NQ!,/XR?M!#t-'S?O!#5OZ2Q6QO7S?P!uew!uL&!#yH'?Q!sVBK!uO4R!uO[6!t9G!+wA,S?S!t9Z!#zuC!uI-!vNG!tc0T!#<6z:Q!$&X-S?U!#;E,?!#cU,!#cYa!#zS6!#z-'4f1!#zM/!#x^$!#x}&!#zC,4O2S?V!#zF+]!+Q]%f4!#;$&39Q!+bD$6W!#{<%1^Q6D!s8$@!#;_+!s9&7!+x+%?!-jQ$f;Q7!,,m$f7!#F0%X!#d@I!#dFH@f0Q2u!#dF;!#:v'fJ!#;r&S!#;w,+01_O=!#;u5|Q?2Q8EQ2kQ={!#;u2m!#WA+p+01d!#Jr~!#JrJ!z4%8~!{G+!#JoUzO2!se'!#JiUf0Q2l!#Ja,z!#Ja:k!v]@O4S?YQ8EQ>0Q?1!wS$}Q=~!#J7>!#?n45dQ6iO3S?Z!#=G%[!sH6?F!#=f'\!#=f&!s/+[!s/4!sJ4!+gf-6e!#=MAS?]!#tA8!,I7'5pO4f1Q?JO4S?^!#=3~!+wC$?_Q5!+wCR!$;R,?`!#IJCs!#6`Y<qQ63O7S?a!#<%Y!$5vB!uq%!$<3-?b!#;T\65O7S?c!sgZ5OQ6!tP$d!vnDt!~2I!#;_$79!~&+S?e!#9jkB!,2mE!#9|,2O2!#9c$?VO2S?f!sB&<z!#vT,1O2O2S?g!#9y%4Rf3O2f7O2S?!#Ne+f7!$0n&f7f5!,^d&S?i!#9q$f:O2S?jQ1^Q<{f<O2S?kQ!,@P&!s[%8O2S?l!$42K!#9uI!#No1!,@:%\!+v=6!$400JfKf\!#:-2!#O#%?!#9F7!s%/!w93!#5\7!$Jg'5cO3!s:'!#NW,!,03/S?m!#57&!s/X!#LI7!$L$$!#L>H!$J+D!#3y}!|_G!+noH!$?q%7!$G2+!$?t+S?n!#3mZ7!$FU_!$7},x!wX%DQ!$F:+?o!#\a::O6S?p!u1%q!#57Z!t%9;O6S?r!#9lF!#\v,sO7S?t!tWC!#7s[!ty:<O6S?u!#9IF!ty-vO7S?w!tWq=O6S?xQ?6O7S?y!#8~j79Q5HQ!#gp'O8S?zO!#KnlU!s+$V!#964i2X4__p!,T-$Xi2Y4__p!,T-$Y!#5EG!,0N'<z!+w+,!$G]14O2S?!$G]&4!$G],5O2S?|!#Kl$:!sV&!$GU,!#LY$4UO2f;!#a2&=Q2if9!#M/,2iQ6<f;!#:9';f9!t$%!sV%@!s=&<f:!#k#%S?}!sA%BQ!,F>,<O2S?~!tr&9f:O2S@0!#b&H!#:WZ!$Gi/!#:c-!s+$X!s+$Y!#b`,Q4[Q4S!#:u7!$H:/!#;'4[f\!#N74!#;/%E!#Ip0Q8EQ>3Q?0Q8EQ4]Q>2Q<]!#;F4Q!#;@=74!#:l$@1!s:&!s/P!#bg7!$?2,!sV-!#:l&S@2!#:o9!#I]/pf2!#_u+!$>V-@3!#`D-!#J+%3Q=F!#myF!#I|_77O3S@4Q!$^^'5x!$^^$@5!#;0G5x!#J22@6!#I#Y!#ZZE!tcP!#^#-@!#ny]!vgF4:!#>$'!$\t+@8!#p?\!#>$;?p!s@<!#<6BkQ!$]N+Y!#U<'S@9O!$]J^!#bSB!yr%!wR-!t6C!#BdCH!,8^5!wjA!#X-,>1!#X-,O8S@:!#:|k!#M-0B012X!#4_A6;Q6>Q1^f8!#8E%2!#:9,!#t7':!#_%$1^f<!#_z$4!+rm&!#9u&7?f9!#9u'9f6!,g:$O2S@;Q6~Q2pf6!uo$!#9,o!#9#5f0Q4W!-,I%4]!#_v;!#8z/!#8m&!#8k$!,f'6!#8a%5Q>~Q8EQ5JQ>4g01;bS@<Q1hQ2ig01<P!s1+=EO3S@=!$,~$@>Q4Cg01=jg01>PO2S@?!sw&7Q>}!sw'6Q@>Q!s@+9Q>|!s@'8!s@'S@@!sC$<Q>{!sC';!sC,A!s`'zQ!sO,yQ!s>&>Q>x!s['=!t:0AQ>w!s/$?Q>@!#ama!'5%P5<!{o+!#`wM!'4~'7E!#`j6!'4p1!uGc!'4AI5<!#F<1!uGOXQ2pQ7E!$-n9!'491!w|&<Q>vQ!xb,u!xb'GQ>t!s/$DQ>FQ!z^'Q@=Q>CO4!xd,KQ>s!s/$IQ>J!sN1H!sN/OQ>r!s/$MQ>N!sN1L!sN/SQ>q!s/$QQ>R!sN1P!sN/WQ>p!s/$UQ>V!sN1T!sN/[Q>o!s/$YQ>Z!sN1X!sN/_Q>n!s/$]Q>^!sN1\!sN/cQ>m!s/$aQ>b!sN1`!sN/gQ>l!s/$eQ>f!sN1d!sN/kQ3!|D%iQ>j!sN1h!sN'!$L'+!s$CS@B!s5/!$:X-g01E[S@C!$L\%>!$L\-@DQ<?O2S@E!#I;$@!yZ%!#K?$!$;A'@CQ@DQ<@O2S@F!sO&F!sO>AO2S@G!sO&G!sO>BO2S@H!sO&H!#l$$!sO8CO2S@I!sO&I!sx>DO2S@J!sO&J!#;r$!sO8KO2S@K!sO&K!sO>LO2S@!->B%@L!#m2&!sO6MO2S@M!sO&MQ!->-$!sO7NO2S@N!sO&NQ>:!sO;OO2S@O!sO&O!sx>PO2S@P!sO&P!sx>QO2S@Q!sO&QQ1D!sO;RO2S@R!sO&R!w7=3YQ<RO1S@SO2S@T!sW&T!tQ=3YQ@SO1S@UO2S@V!sW&V!uS=3YQ@UO1S@WO2S@!#P{%@!$E#$!sW<WO1S@YO2S@Z!sW&Z!sWAYO1S@[O2S@\!sW&\!sWA[O1S@]O2S@^!sW&^!sWA]O1S@_O2S@`!sW&`!sWA_O1S@aO2S@b!sW&b!sWAaO1S@cO2S@d!sW&d!sWAcO1S@eO2S@f!sW&f!sWAeO1S@gO2S@h!sW&h!sWAgO1S@iO2S@!-\B%@j!sW'!$X4+!s$OS@keQ@keg01F_Q@DQ!$X[$6GQ1hO2S@lQ;W!s4%Q<?Q=sO4S@mQ2@Q!s@0@!s@&n!s@4A!s@&o!s@4BQ=zO4S@p!s@4C!sZ&q!s@4DQ>1O4S@r!s@4K!s@&s!s@4LQ2lO4S@t!s@4MQ5NO4S@u!s@4NQ>:O4S@v!s@4O!sZ&w!s@4P!sZ&x!s@4!~v$4S@y!s@4R!u`&z!s@3@S!st&{!s@4U!tP&|!s@4WQ>EO4S@}!s@4Y!s@&~!s@4[!s@%A0!s@4]!s@&1!s@4_!s@&2!s@4a!s@&3!s@4c!s@&4!s@4e!s@&5!s@4g!s@&6!s@4i!s@&7Q2ZQ@lO1SA8!#mW2!s$GSA9O2SA:eQA:Q8EQ1!-M|+!$x?$f0O2SA;!|z%A;!#6T%SA<pB112!#>U$!sZ2!$W<$!s_%!-5P%A=!s_+>!s_%SA?!sb7[!s]%!%wV$QA@!s]+A!s]'B!$Rj$ACO2!%>0$HGSADQ3of0O2QA<epB0124Q8EQA?QACQ1hQADg01K7!$-p&!sO$>!sO/B!$xd%ADQ!/,9'!sM%A!sM'!#Ap&!u+2g01N3SAE!#AB%@!#AB-AF!v_%3SA!#@J%AG!uG&!v\9AEQAF!v_-3SA!#@Z%AH!s_G[!sZ%!#@e%AI!sZ1!#5v&SAJeQAJeg01O8!u-&?!u--!z'33Z!}#$!s=4!$\l%!sB8[!s=%!zS+2SAKeSALQAKQ8Eg038jSAM!$mm+AFQ;Wg01QJSANQ2aQ<TQ2fO4SAOO4SAPQ1^Q!sV4Q!sQ&J!sQ&QO4SAR!sQ@HQ<SQ7H!%H-$ASQ4DO4SATO4SAU!s_E4kQ7HO3SAV!s_&WO4SAX!t@FQQ4kO3SAY!s_&ZO4SA[!s_FUQ7QO3SA\!s_&]O4SA^!s_E3<Q7UO3SA_!s_&`O4SAa!t@F\Q3<O3SAb!s_&cO4SAd!s_E2XQ7\O3SAe!s_&!wZ$g!s_FlQ2XO3SAh!s_&iO4SAj!s_FBQ2lO3SAk!s_&lO4SAm!#3#%nO2SAoO2SApO2SAqO2SArO2SAsO2SAtO2SAuO2SAvO2SAwQ!&'U+fO2SAxQ2iQ5!%~K$SAyQ:d!#Te~!#Te-=Q!'b$-SAz!'b'X7E!%96$A!-qn$SA|!#TvF!#3X'!%0z$AF!%70$A}!'e{$A~O2SB!-E#%QA}!%76$!t-$B1O2eg03:2SB2!s_$TO2eQ2ap-0Q2:!x#&AOO3g03;7SB3!xI027!sH-SB4O4Q!sm%B4O2!%^i,101eQAPeSB5Q8EQARQAv!x&,3mO2SB!+4/&1L!%9L$!tn%7!$;0A!$9>,!$8tD!$&Pf!$7+D!#}FD!$5tD!$5Ur!%D2+8SB8!$5U~!$5U3?fQ?gQ?hQ?iQ?jQ!$470Q?l!%>Q%!#x]o!$46\LfMf^p+01Up+01Yp+01]!$46r!%X$'dQ?ZO!$3x'B9!sP&B9!$ez/B:!$2so!$1'D!$/BD!$-3E!$+ZC!$'xl<!+7k2SB;!$'t~!#o|,B!$'dN!#7M&f3O2SB<Q!#p8$3!#p8,!$QN$1^f9!sS&!sF$!$'H$!$&e$!%Kt,!#pU&8!$ee,>!s[&:!-XY$!s>+@Q2iQ6!$f7'<~!#6k%?l!#6k+!}8p!$&o~!$&o+Lf]f^f_!}a5C!#;hDIO2SB=!#4+%!v,&B=!v,,O2SB>e!#:n%<JO2SB?!#;`4QO3Q!#;[;QO3SB@!#;[+@!#;[2SBAeQAReQ8EQAUQAuQ!%/p%!#@b$IO2QAyO2SBB!s<&!#G'$2SBCQ!/VH%3<;SBD!tO,7JQ3aO4Q4DO3SBEO2SBF!$T`%1!$T/m9LQ9UO7SBG!}|,!sP:NQAz!#o0D!|5$^Q9OQ9WO2SBH!s4$RQA|!#o20!&Ns%!+ox%2SBI!xY/SBJQ8EQBCQBEQ1EQ3w!ui4!$,k%!%OuH8[Q5DQ5;!$'3'!u99QBCf0!tV%i2Z7!/Y&%!s7$ZSBKg03=;SBL!wl-IQ3aQ9TQ9Z!tu%g03>Jg03?5SBM!#Nd'3a!zY&!/UD%2BO2SBNg03?OSBO!#Nv%BMQ6HQ2ig03@4!sb+!sZ'!/3f%!#3j&Q3aQ2B!s<&!sv%PO<!vDa5CQ5DQ6M!vDDN!vD'O4!v;'QQ1=!{C'I!&#L$f0O2SB!#hD%BRQ9[!}D%SfKf1g03@VSBT!sZ31O2SBUO2SBV!s]$U!s]$SB!0K2%!s<+1J!sZ$B!#S\%BXg03A=SBYQBVQBW!sO31hf!-$w$4Q2BO1SBZO2SB[O2g03AfSB\QBVO1QBO!#85%2p!sY0p!s=&B\Q2pf!#YU$B]O1i2[1y!sK$[!sQ%SB^QBUQBU!w`&!uA%_Q9[QB[g03BDSB`Q!#9P5J!t>/!s1:J!sS&!t%$g03Bj!s7%g03CMQ1J!tg%O4O2i2\1m!s]$\!s+$GSBa!,'5%!tf%7IO2Q6ZQBZg03D1!z@&!#;%%HQ6H!tR:6G!sg&!+1g&!s>&!zL%BPO<SBbOBO<!&C=$SBcQBXQ3sQ3uQ3yQ3zQ!/j~$4kO2SBdQ!/js'4k!y>%24!#:c3SBe!/j6%!/j^$4k!/j^+!tM$5SBf!/jX/!sh0!sF$g!tF&2lO2SBh!tF,2l!tF+2r!tF3i!tF02l!tF5j!tF0!sh0!sF$k!vr&!%]^=!#7WP!#5=@\Q5!-PcLkQ5HQ8^!$9J+Bl!#8SB7D!szG!/?g'O7SBm!#C?H!z='!~l$8]f!/pr$f1Q8_!~?%nQ1^Q7FQ2pf2QA{!s;%o!#@W4f0!#3P%9O2SBpp,2spf7O3SBq!#8$&]9__sat594!&ai$]i2^!s9+!%`-$^i2_!s9+!$fH$_i2`!s9+!#5N$`i2a!s9+!/9:$ai2b!s9+6!s9$bi2c3Hx!#61$cO2i2d2Hx!um$d!|M%O8!#}|2!#U8%7HO2SBrO2QB1!#5W%!#>p%Q!#>k-1GQBrO1g03DVSBsQ2\Q2]!sc$O1!#?&%!vN%te!#@t2ASO4SBu!#AH4T!#AH>TO3SBv!#AH+v!#AH4weQAU!#AH$XQAt!#AH0L!#;V$7I!#C%'!#G}&!#`t$2SBy!u^67M!#AK-zO2SB{!#AK^!#A+E]!}$H!#Kz'!#AVG!#AK%_Q2iQ9Q!uy&!{0/Q!#AD2|Q8EQByQBz!#ADg`Q5DQ8[!#=~Cy!#=~&!s+$ZSB}Q!#A4/LQ3aQ9`Q9bQ!#>?/LQ!#>5-c!xP%~fKf1Q!#>0+L!#;c$C0!#=~&cO2SC!{M&!s<+1JQ7L!#=~+C2QBYQC0QC1!sJ3BZO2SC3O2QB\QC0!#=d?!#=<'B_Q9cQC3Q!#=+^Ba!+=5%!#<J%L!#<J&Q!#;R/C4QC2!#;R/BdQBeQBfQBgQBhQBiQBjQ!#9&~!#9&6a!#9&Tc!#8-+C5!|Q+!#89Xb!#89,d!xR%6Q!#8#6Q!#7g&!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!#@,%!#6dB4kO2SC!$kQ%B!/[p'1^Q!#4471GQC7O1Q!#6g$7H!sf$!#6g0C8!#6g4VO4SC9!#6g4W!#6g>WO3SC:!#6g'C:!#6g3C;eQAX!#6g$[QAs!#6g0R!#6g%L!#6g&C<!}6'!#Bc%C=!#6g6S!#6g,C>O2SC?!#6g~6Q9h!zeH!#6gWjQ2iQ9^!#6gEC@Q8EQC=QC>!#6ggeQ5DQ8`!#6gBC=!#6g1CA!#6g0RQ3aQ9kQ9m!#6g0R!#6g/n!xP%B!#6g1R!#6g%C!#6g&nO2SCD!#6g%C!#6C,R!#6g,EQBYQCCQCD!sJ3!#6g$F!#6g%C!#6gLnQCF!#6gcRQ7R!#6g&R!#6g9GQCE!#6g~!#6gXf!#6gTh!#6g,H!#6gag!#6g,i!xR%I!#6g~!#6g57QO2SCJ!#4B$C7!#6g,!#4471GQCJ!#6g'4k!sf$!#6g1K!#6g4YO4SCL!#6g4Z!#6g>ZO3SCM!#6g+M!#6g4NeQA[!#6g$^QAr!#6g0V!#6g%R!#6g'O!}6'U!un&P!#6g6W!#6g-!sM$R!#6g~6Q9t!zeH!#6gWvQ2iQ9i!#6gFSQ8EQCPQCQ!#6ggjQ5DQ8e!#6gCP!#6g2T!#6g0VQ3aQ9wQ9y!#6g0V!#6g/z!xP%U!#6g1V!#6g%!#]P'zO2SC!#]P%C!#]#-V!#6g,XQBYQCVQCW!sJ3!#6g$Y!#6g%V!#6gLzQCY!#6gcVQ7V!#6g&V!#6g9ZQCX!#6g~!#6gXk!#6gTm!#6g,[!#6gal!#6g,!#=%%\!#6g~!#6g6!zF$]!#6g%J!#6g-P!#6g9]!#FP+Q!sf$!#6g1^!#6g4\O4SC_!#6g4]!#6g>]O3SC`!#6g+`!#6g4aeQA^!#6g$aQAq!#6g0Y!#6g%V!#6g'b!sD&!$64$2SCc!#6g6Z!#6g-dO2SCe!#6g~6Q:1!zeH!#6gV:3Q2iQ9u!#6gFfQ8EQCcQCd!#6ggoQ5DQ8j!#6gCc!#6g2g!#6g0YQ3aQ:4Q:6!#6g0Y!#6g-:!/TM$Ch!#6g1Y!#6g%i!#6,%:7O2SCj!{H&i!#6C,Y!#6g,kQBYQCiQCj!sJ3!#6g$l!#6g%i!#6gK:7QCl!#6gcYQ7Y!#6g&Y!#6g9mQCk!#6g~!#6gXp!#6gTr!#6g,n!#6gaq!#6g,!'>h$Co!#6g~!#6g53<O2SCp!#6g%]!#6g-c!#6g9p!#6g+U!sf$!#6g1q!#6g4_O4SCr!#6g4`!#6g>`O3SCs!#6g+s!#6g4teQAa!#6g$dQAp!#6g0!#94%7Y!#6g'u!}6'\!un&v!#6g6^!#6g-wO2SCx!#6g~6Q:=!zeH!#6gW?Q2iQ:2!#6gFyQ8EQCvQCw!#6ggtQ5DQ8o!#6gCv!#6g2z!#6g0]Q3aQ:@Q:B!#6g0]!#6g/!-[|$C{!#6g1]!#6g%|!#6g&CO2SC!%7S$Q!s<+1JQ7]!#6g,~QBYQC|QC}!sJ3BZO2SD0!#6g%|!#6gLCQD0!#6gc]Q7]!#6g&]!#6g8D1QC~!#6g~!#6gXu!#6gT!/w&,D2!#6gav!#6g,x!xR$D3!#FP~!#FP6\O2SD!/8;%Cp!#6g-v!#6g8D4!#6g'3<!sf$!#6g0D5!#6g4bO4SD6!#6g4c!#6g>cO3SD7!#6g'D7!#6g3D8eQAd!#6g$gQAo!#6g0`!#6g%!#94&SD!$>5&!$TD$2SD:!#6g6a!#6g,D;O2SD<!#6g~6Q:I!zeH!#6gWKQ2iQ:>!#6gED=Q8EQD:QD;!#6ggyQ5DQ8t!#6gBD:!#6g1D>!#6g0`Q3aQ:LQ:N!#6g0`!#6g/O!xP%?!#6g1`!#6g$D@!#6g&OO2SDA!{H%!s<+1JQ7`!#6g+DBQBYQD@QDA!sJ3!#6g$C!#6g$D@!#6gLOQDC!#6gc`Q7`!#6g&`!#6g9DQDB!#6g~!#6gXz!#6gT|!#6g,E!#6ga{!#6g,}!xR%F!#6g~!#6g52XO2SDG!#4B$D4!#6g,!#4471GQDG!#FP+\!sf$!#6g1H!#6g4eO4SDI!#6g4f!#6g>fO3SDJ!#6g+J!#6g4KeQAg!#6g$jQAn!#6g0c!#6g%`!#6g'L!sD'l!un&M!#6g6d!#6g-NO2SDO!#6g~6Q:U!zeH!#6gWWQ2iQ:J!#6gFPQ8EQDMQDN!#6gg~Q5DQ8y!#6gCM!#6g2Q!#6g0cQ3aQ:XQ:Z!#6g0c!#6g/!$D[$DR!#6g1c!#6g%S!#6g&[O2SDT!{H&S!#6C,c!#6g,UQBYQDSQDT!sJ3!#6g$V!#6g%S!#6gL[QDV!#6gccQ7c!#6g&c!#6g9WQDU!#6g~!#6gW90!#6gS92!#6g,X!#6g`91!#6g+9!#4T%Y!#6g~!#6g6lO2SDZ!#6g%G!#6g-M!#6g9Z!#6g'2X!%91$!#6g0[!#6g4hO4SD\!#6g4i!#6g>iO3SD]!#6g+]!#6g4^eQAj!#6g$mQ!%?a$1^Q!$q0$7c!#6_'_!ul'B!uf&`!#6_6g!#6_-aO2SDb!#6_~6Q:a!z]H!#6_WcQ2iQ:V!#6_FcQ8EQD`QDa!#6_f6MQ!&-k-!#6_<`!#6_2d!#6_0fQ3aQ:dQ:f!#6_0f!#6_/g!xP%e!#6_1f!#6_%f!#6_&gO2SDg!{@&f!#6;,f!#6_,hQBYQDfQDg!sJ3!#6_$i!#6_%f!#6_LgQDi!#6_cfQ7f!#6_&f!#6_9jQDh!#6_~!#6_X4!#6_T6!#6_,k!#6_a5!#6_,!#l4$Dl!#6_~!#6_%!$z}$DZ!#6L-`!#6L8A~!#6L+!-xQ$!#6L1m!#6L4kO4SDn!#6L4l!#6L>lO3SDo!#6L+o!#6L4peQAme!%N_;g01PA!t+1@Q;U!t/%O2SDqQAOQ2@QDqQAQ!s/'T!s/'W!s/'Z!s/']!s/'`!s/'c!s/'f!s/'i!s/'lQ2ZQDq!'Vu:SDrO4SDseQDsg01RPSDtp,2fxQ1Wg01S\SDuQ!'Rm'@i!&kJ%DvQ2@Q2aQ2f!s/&4DQ2ZQ2a!$uF%DwQ2@Q1pQ=mO1Q=9Q=m!&|<$2Z!s<'O1O3SDxQ=oQA9QDrp+02AQ;nQ;o!%4~$Q1!1h:/g01U2SDyQ<FQ1}O1SDzQ2@Q=mQ;v!$d\$!s4,!06P%1SD{!s<&<S!sE-\O1SD|!s7-]O1SD}!s7&=jQ=iQ<FQ4?O1O2SD~!sj'FQ2lO1SE0!s7,3CO1SE!tJ/aO1SE2!sY-4!ti+=i!s='I!t:,<E!uH$!$fZ%1O2SE3!tX31!2G=330!&oy,E4O1SE5!sc%6!t2'V!tR9!sz'3@!sV%7!sM,!t55E4O!&rf-E8O1SE9!ud,<!s<$:!si,;X!t8-g01WC!tN+!'&+$FQ;YO1O!v?/!'6U%!vc-<5O1SE;!s7-6O1SE<!s7-7O1SE=!s7-8!sg09!s40:!s4+<FQ2E!s4/1BQ7OO1SE>!s<0D!s4/5UO1Q2Z!zu%3!|X:E?!sA;!s$3SE@Q2@g01Z[SEAg03E6SEB!%5n%3aQE=!%=-$EAQ!s=&l!s=$<!s=3X!s=$;!s=27\Q3a!um$4O1!sB23<!sB'3!sB47U!sB'2!sB5Q!t9$:!s=24k!sY&;w!sY5H!sY$2!&~x$EA!vY7SECQ@WQ!%?j$!%N['!%NJ'!%N9'!%N$'!%Mo'!%M^'!%MM'!%M<'!%M''!%Lr'!%La'!%LP'!%L?'!%L-'!%Ku'!%Kd'!%KS'!%KB'!%K1'!%Jx'!%Jg'!%JV'!%JE'!%J4'!%I{'A7!s/&!%C#->E!%C#<!sB8[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=8;w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=8<0!s=9!wM9<2!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=%!%R/X!s$cSEDQ2@QANQ<T!s/'J!s/&AS!s/'V!s/'Y!s/'\!s/'_!s/'b!s/'e!s/'h!s/'kQ2ZQAN!#4z8E!s,%!#Cg,ANO2SEGQ!%F}$!t`%<TO!#5h$GO1O3SEHQEE!sX&!s%%=mQ1hO2SEIQ6GO2SEJQ=mO2SEKQ;WQ!s4$!s/$IQ6!t$$!sV$!'mv$O4!'MY$<V!t2&K!t2%LO9SEMQ=ZQ4CQ;Ug01[aSENQ3}!'>8$2SEO!sz$!s9+Q!sU$O4SEPO2Q1?QEOg01\jSEQQ1WQDuQDvQ4DQDwQDxg01]kQ1z!#CR%6\Q1hQ;nO2QDrO5SERQ!'?I&8QEPO3dQ4Eg01_WSESQ16f0O1Q16f!18,%1?Q16f2O1f1f!/};&hQ2Af3!0g`$A!'[O%3SET!#KY$!sI,2!#L$$Af2f0O2!sc&6f3O1!sA$!'|Y%SEUQET!sB&4O1!t$$!sB&g01`_f2!tJ%f0n20!#Ie&12!s-%0i2e2!0%g%ei2f2!0%f%f!s+$GSEVQ!uM4E!%5b$e!s+$f!s+$GSEWf0Q1<Q1{Q1GQ1zO1SEX!%'r&z!w=%1!+&T'{!uO$Q1<QEXO2O3d!%&^%SSEYf4f3!u&&L!'}[,^g01aCSEZ!%V&%B!%X2-E[g01bHSE\QEMO1SE]f!/l^&!+:t-g01cLSE^g01dTQ=og01e\O2SE_QE]O!wW$fO3SE!38U$=Q1@!wK%SEa!'Bb%D!wt'b!#PO,!2RQ$1f_SEc!#M3+E[QEMO4!+1P4B!+1P1Ed!+Ag'0!'AB%!uF$gcSEe!uF&fO2O1g01heSEgQE!1\%%g01ilSEh!sK&iO3!/_u%!#Wt$!x2$3O2!vd/Q!v_+C!v_0jQ!vR0!uy+EaQ;cO3SEk!ug2Q!ub0j!ub/;`!uG5jQ!u:%QEgQEj!s]'!u$9!+58IE!vf3l!+/1$Em!u;$2!s+$!+'j8XQ;YO7SEn!sJ$!+4a>E!+4a<E!+4a<E!+4a<E!+4a<E!+4a<E!+4a<E!+4a<E!+4a<E!+4aaG!{~%o!+1h7Ep!x=-!zG-f0!zC3E!zC0q!zC=EoO3SEr!zC@q!zC/El!zC5q!zC/q!zC;!to0F!to0sQE]!16,$!to1!v5+H!~~'t!tx@s!~y:F!{93u!+Mb-!u;%s!u;/s!u;9!|PJI!t=3v!|P&w!|P,!|2FI!|2=I!|2=I!|2=I!|2=I!|2=I!|2=I!|2=I!|2=I!|2bK!|2%!+HG7SEy!|2<!z;+H!z;0zQE]f3!z;51@!&Ru$QExO3SE{!z8?!s~%I!s~0|!|E0v!z0+4!z0'|!z0/|!z0;!tc1!+P#'L!{x'}!tfEJ!tf0~!|3:J!zt2F0!u%+5!u%'~!u%/~!u%7!|1JM!t;31!|1%F2!|1PM!|1=M!|1=M!|1=M!|1=M!|1=M!|1=M!|1=M!|1=M!|1bOf!+V53!|-&F3!|-<!y~/!09e'!225%SF4!y~EM!y~/F5!y~/F1!yc+8!yc&F5!yc-F5!yc9!t57N!t506!{5:N!yx37!tP+9!tP'6!tP/6!tP5!{3JQ!t938!{3&9!{3PQ!{3=Q!{3=Q!{3=Q!{3=Q!{3=Q!{3=Q!{3=Q!{3=Q!{3bS!{3=:!{3<!yM5P!yM0;!z\08!y2+<Q!'f&-Q!sZ0<!yE/<!yE7!y03R!y03=!t7+!1`n$}O1SF>!+eqYR!0I-CR!0I-CR!0I-CR!0I-CR!0I-CR!0I-CR!0I-CR!0I-CR!0I-,!wY&SF?!#~1+!xZ%!wI2!xZ+R!xZ0@QDz!xZ+@!xZ'C!xZ>S!0;`9>Q!xO\S!xODS!xODS!xODS!xODS!xODS!xODS!xODS!xODS!xO5!~t%ef0O1SFAQF?QEVQ!#Y+'~QF>!#X|&}!#X|2~O!#X|&F>O!#X|/FB!#BM&LQF>O3SFCQ!1lH$F>Q1=!xj5U!xj:@f0!xiZU!xiDU!xiDU!xiDU!xiDU!xiDU!xiDU!xiDU!xiDU!0TB-F!0:~&!~8$?f1Q1~f0O6SF!0;s5T!wb:?Q1~!wcZT!wcDT!wcDT!wcDT!wcDT!wcDT!wcDT!wcDT!wcDT!#6w6FfJf@QFDf0!}8$sQFDO2SFGQ8Eg0083SFHf@!#fM+=Q1@f@!'}X%E>!'}X$FIO2SFJQ1GQ26O1SFKO3SFL!sZ85U!sZ&MO2SFN!sZ$4O1O3SFO!sW22FO2SFP!sI/Q!sI3LO2SFRQ1GQ;XO1SFSO3SFT!sL3NO2SFU!sL$YO1SFVO3SFW!sI0QO2SFX!t:$!$$T&SFYO3SFZO2SF[O2SF\O2SF]O2SF^O2Q!+%n,f@Q=!sC$_!+%],SF`!tV2=^O2SFa!+%O$Fb!sD3aO2SFcQ1GQ4^O1SFdO3SFe!vd81BQ4QO!3pu%FfO2SFgQ1G!1P1&E5O2O1SFhO3SFi!sh82l!sc&jO2SFkQ1GQ3AO1SFlO3SFm!sZ8=!3uC%FnO2SFoQ1GQE8O1SFpO3SFq!tx;14!tx+rO2SFs!uY$HO1SFtO3SFu!s_<N!s_+vO2SFw!we$lO1SFxO3SFy!s_8;[!sZ&zO2SF{!uP$CO1SF|O3SF}!t;;7P!t;+~O2SG0!t;$EO1SG1O3SG2!tt<1Q7OO1!sd'G3O2SG4!v;$>O1SG5O3SG6!sd<2Q2}!sd-7O2SG8!x:$DO1SG9O3SG:!sd;2~!s_+;O2SG<Q1GQ5UO1SG=O3SG>!{J0cO2SG?!uN$^O1SG@O3SGAO2SGBO2SGCO2SGDO2SGEO2SGFO2SGGO2SGHO2SGIO2SGJO2SGKO2SGLO2SGM!#<^%!#8K&=\O2!s6$?!2&'&!{s'!#8Q$!#44$F_f8Q=\Q4C!#nY$Q=\Q!,&P$2c!s/&Fr!s/'v!s/'z!sJ'F!s/&=a!sA'f!s/'I!s/'M!s/'j!s/'n!se'L!s/'N!s/'Q!sJ'~!s/&G3!s/'7!s/';Q2ZQ2`!$2T<!s$/SG!#8>&6SGOQ8EQFbQGL!vK3^!vK2M!vE/SQFaf8Q=^!vE-^Q!t#/P!t#$eQGKg01klSGQQ1=Q!#3G$!#GU'U!#GU-GRg01lJSGSQE!#3v$O2O1QFdf<Q=aO1SGTQ4C!sl$dO2SGUO6QFe!#B2&d!t{/Fd!t{'QGUQ1@fA!sv$f0O6SGVi2g1ApB212g!ts$iQGJQ!tn&g!tn&GRQ!tV%Ff!tV'hf<QFfO1SGW!tV'hO2SGXO6QFi!tV'h!tV0h!tV,X!tV%Ff!tV'Y!tQ-mQGI!tQ'k!tQ4j!tQ'lf<QFjO1SGZ!tQ'lO2SG[O6QFm!tQ'l!tQ0l!tQ,[!tQ&j!tQ'\!tQ-qQGH!tQ'o!tQ4n!tQ'pf<QFnO1SG]!tQ'pO2SG^O6QFq!tQ'p!tQ0p!tQ,^!tQ&n!tQ'_!tQ-uQGG!tQ's!tQ4r!tQ'tf<QFrO1SG`!tQ'tO2SGaO6QFu!tQ't!tQ0t!tQ,a!tQ&r!tQ'b!tQ-yQGF!tQ'w!tQ4v!tQ'xf<QFvO1SGc!tQ'xO2SGdO6QFy!tQ'x!tQ0x!tQ,d!tQ&v!tQ'e!tQ-}QGE!tQ'{!tQ4z!tQ'|f<QFzO1SGf!tQ'|O2SGgO6QF}!tQ'|!tQ0|!tQ'SGhQGg!tT&z!tT'i!tT,G2QGD!tT&G0!tT4~!tT&G1f<QF~O1SGj!tT&G1O2SGkO6QG!2:%&G!29z/G!#6o'QGk!tQ&~!tQ'l!tQ-6QGC!tQ'4!tQ3G3!tQ'5f<QG3O1SGm!tQ'5O2SGnO6QG6!tQ'5!tQ0!#Im'QGn!tQ%G3!tQ'o!tQ-:QGB!tQ'8!tQ47!tQ'9f<QG7O1SGp!tQ'9O2SGqO6QG:!tQ'9!tQ09!tQ,q!tQ&7!tQ'r!tQ->QGA!tQ'<!tQ4;!tQ'=f<QG;O1SGs!tQ'=O2SGtO6QG>!tQ'=!tQ0=!tQ,t!tQ&;!tQ'u!tQ&!tH&?!tH32c!tH'@f<Q2cO1SGv!tH'@O2SGwO6QGA!tH'@!tH0@!tH,w!tH%2c!tH'x!tH%!$Q\8O4O4Q!#Ik$e!|<$LQF^!|<'J!zf4!#M4$1Q1GQ=<O1SGyf<QFIO1SGz!t{'yO2SG{!2=o'FJQGyO3SG|!u1'y!u1/FK!|R,}Q!2A^0Q5WQ26Q!2AH-!s%2!&H,'=B!&Go$G~!s:&!+X0'!s8+!s/K!$[1$!#=|2!$`m+!'@Z-!'@9/6!1^<-f!'cc83Q<hO4!'A,-O4SH!$dLC!$[P?!+UA$!'<a+H!+0<D!'yMa4QO2SH2!'dl$H!+/I$!'dlNH!$m,+!tyC!1Iv~!tU+!sSA!uW%!1IvM!&L',H1!&KP&SH4!$_zH!s+$!+YnN0f1O3Q=OQ!+Y/15f6O!#kh+!s+;!$`c'!s+$!+X}8!'sZ;6Q5WfTfbfcp+01k!1Fg7O8!~h&Gy!~L$SH5e!#:E%IO2SH6f0O6!#=F,OQF]!#40&N!#403M!#40+24O1f<QFMO1SH7!#4,%!#V=&2SH8O6QFO!#HV&!s>%!#4%-!#Vh'!#4-%H9QH!tz'!sU+!sJ'eSH:!u+&M!#6X%H;!u+-QQF\!u+'P!#8'3F!u+42FO1SH<Q!tt%Q!tt2H9Q!t='2F!t='=!t=-TQF[!t='R!t=4L!#@c&Sf<Q2LO1SH>!#@c&SO2SH?O6QFT!#@c&S!#77/S!#9B'H?!#7j&S!s=$!w}&2LO2SH@!w}2WQFZ!t`&1@f@Q4vQ2`eSHAO2SHB!tq3HA!v0,1JQ2a!&ry$mlSHCQ24Q=<O!'D5'Q24!,Aq0Q;YO2SHDO1SHEf<QHAO1SHF!uX&HEO2SHG!#9w'HBQHEO3SHH!uf&HE!uf0V!uf+!#9t1HDQ;YQ59!s]$hQ26!}%+!u%+Q!t|$f0!t{EIQ;Y!t7&>SHJ!sz'4QHJ!u-$h!sN$Q26fLO!|d$R!u7&h!tV%O3eO8!wF&NO2SHK!wF-!xw&X!xw4Q!xw'Yf<Q2QO1SHL!xw'!te$MO6QFZ!xw'Y!v70Y!xw,M!xw'Y!s=$!xw'Q!zY'N!#?J4Q23f@!$?6;!#Pv&!#go'=!#R}/!,OL%!tM%p+02P!yk%2=O2f8Q2=Q!#S-'2=!#S--HOQ2`Q2gf:f1g021gf1QGNQ2eQ4Ef0O5O2i2h2H!,a=$h!s+$1SHPO7!u7$O!s+$Si2i4__rc!s4$i!sK$Oi2j4Hin!1LF$j!&G\$n211!xY$1012!xb&!sF$!,ad$P!sLCi2k2H!,bQ$k!sxH3!sL'0!sL-124000i2l1!#Ld$li2m4Hsok!s4$mi2n3Hf!#NR$ni2o3Hv!s3%oi2p5Hpins!s5$pi2q4Hsc!$y]$qi2r3Hs!uy%r!,IW9!,Lv,;jQ!,KB:!&|~$Ti2s2CZ!s2$sf0O1Q3NQ;QO1!s|$!,KOJ\O3SHQ!,KO,!s7$R!,KObHQQHRO7SHS!,KOh!+y}&!,E#%!+k<,!,C4,2fQ!,C/2HT!$S8'3SHUO3SHVO3SHWQ!,B'1HV!&hR-Q!#>X5!#GE-!s/4!,@~5g!s8,!2MS8!'`S;!#F|+!s6$!,@9$8!}^$!#Fc,!,@f8<i!sL3SHX!#G3Ag023KSHY!#FAU!+x|$RO2SHZ!+uu/O6SH[!#E?C!$}iU!&q9$HZ!#Hj'\Q?pO7SH]!t<C!,AXD!,@=D!,>o[!,>:<<uQ?r!#G'/!,8b+!&k7hi2t4__x8!s4$t!s+$!&kE&!{TA!#Ft$7Q24O3g023oSH^!}U%SH_Q!+%S$9O2SH`!+&v+8f7O2!+&`,!1gm$!+R0+!1hy'!$C@+i!1yB&HaQ!&l5$7!&_I+!sg&!sN%4Rf6!s3+1Jf6!&l=%9!sJ$4UO2f>!t>-70f<!t=$!'p7$;!,:/&Q?!,9%,!u&$!u<$b!,92-:!&gB$Hc!,6?0Hc!,6?'Hb!,92R!#JDO!s+$!&lb$t!s+$!&lh%!,9J$5V!+|a0!,9PG3f:!,9T7B!yh$!#J|%Q=3eQ!,8G2HUQ!,2,-!#6U+!'+A/!#6'8!+:%,!s/%=A!+^S$Hd!&wT&H!#64&!s/]!#VcA!,/=D!#5V9=JO6SHf!~UC!,-LE!#5C[!,/Z+HgQ!2SNG!,/_~!,/_6!vZ;LO6SHhO8!#4~o!,FP9=MQ!#4L+iQ=NQ1^QHaf8O2SHj!#40&W!#40,!%6P$HkQ7>Q!'iI$H_!}zv@f0!}e4!,/H7:!,/J3!,C}1NQ=RO1e!s/$SO1!,/03HTO4eQ!,-}+Q!,-x:HWO3O4SHleQHlQ!,-s$!,-b'HTQ=YO3SHm!,-96HmO4SHneQHnQ!,#V'=uQ?5Q!+k'7!+jV3!x+6!+io<5!#AJ15Q?I!#A1&rO!'zbC!#?i[H\Q!2`WF!+je[65!+jM_7Q!+im]?p!+im0!+iF+O!'41nB!'tXC?Q1hf4Q24O3!}q+Q!+A\$6O2!'tr%9!}b$!2N#27!+U4,f=Q?WO2Q6~Q!+Tor!#<`$!s+$!'t:+!'&D'!~3$!+iu;6f=!+iy8!'t45!+iy1!+iK,!#<H>!+hr'!+hC4!+g++G!sJ=B!#kaO7Bf6Q=G!,E22@3O4SHo!}B~H\!+L5$H!#HJC!+f=D!+daD!+dBD!+b|D!+b3D!+`p\7Q!+`C?O!+#Yn!z=;Hi!#I-+6O2SHq!#I5$r!#jR%!sC&]!}}$2if6!}c'@;!s_,:O2SHs!#Hk%:!sg%t!+`B,!sB,!,\n$Hu!~Q-?Q2i!#I,$O2Q2pf9!+:0~!+:0&!#HO+2u!#=hA!+`j+6f=!+`n=A!~j6|Q?2Q!+\VE!~y@[!s/d!~y9SHv!#Wf8!#=7%!#Wk24!+8|%f1QHoO4SHw!#3-d!~gF!+[G~!+Xb$Hx!tSD!+ZV]!#Wy$y!sgZ5OQ?rO7SH!#I~+!+Y]0O!+3_~!+3_<HiQHrQ6xQ6{!#U#+5!+FD$SH{!+F4+!+3=-7!+F4&SH|!~v%f>O2SH}!#IV%@O2SH~!'A|%24Q@0!~g~!~g0!s+$!#>V+!'LF'!~y3!'LL9!~x'!+Y`:!'Am/!'LP7!#c0D!+Y/a?m!#>aC!#b<C!~/G]!~/~!~/+!+X/[?r!s@<oQ?uO7O7SI0!t'[xQ?sO7SI1!#3V{!+T`9>O6Q?vO7SI2!t#q?O6!+U^$I3!#4-+!+Te3O!'Oslt!#4>;B012Yi2u4__p!,uz$u!|RNH_Q!#ca'6}Q2\f7!#aL$I!+z#%!+f8$I5O2SI6!#ck+=0!sE%8!#ck+Hq!#ca%6!#ca,7!#@]&>!#cY48!#cY+?!sM'AQ2if;!+U:1?!3%R$!sc$=f;!s}/D!s=&>f<!'Q7/F!#6[&!#B8$I7!,8@0>!s0%1Jf;!s_$!#B9_!#6\T!#cz5!#6h-!s+$Y!s+$u!'Qj4!#6z<!'Qp=!#70&!+Ue>I!#C04!+UeEp!'\u@!+U`X@1Q!+U/U7Q!-4I$!+U#5!#sA%h!-4w-O4!#O9~\Q!36HF!+TbD@!#XS]!+Rg]!#8`=u!#87=!+R23!+OM+O!'^Y~!'^YN=Q!#Z&+HjQ!#dL$1^f<Q!+bo&!s5$?!']_&f6!+O_4Hu!+bV/8!'^d'!#3f$!-p_$f8!+OcN!#3MZ!'^,>!+O{-!#O5@!+P%0!#35,p!+P,-D!#3%1!+CE1!+5<%Q!++Y%!'}`&QAPQAwQ!'qC1B6Q!'p}3!#G{9!#NO+!#Ms~!#Msp!#MTf!#M5D!#Ln,B!#?bt!#Ln`H{QH|QH}Q!#L&-1JQ@0!'q:V!|,U!#L2h8f?!'q\?!#L2`!'p{,!#K,~!#K,N!#JcD!#J$D!#IaD!#H`D!#H%,!'pn0O!#G}~!#G}/!s+$!#GuTI6Q<|!#k}$!#Fs'5Q!-=T+>!#E|&@Q2if:!#F5,BQ!+tP&D!+tP$?!'pH&@0!'pHY!|FU!#Et~!#Et8!|r%!'pj9G!#9j1B>eQB?eQ!'o26BBQBFQ!'k[-BKQ!'j#:!&9j$!'fe$Q!'a74!&6\9!xm0!&<63!#m^&!#EX:!s64of3!#Eh0O4SI8!&?`Cl!~hD!$'VC!#F7:gQ5E!#CG,BmO8O8SI9!}'T!$$T0Bn!#ue%3!#ue4?{f5!$4c'6:!,L3$pf4Q1JQ6!$3m$!#8~2SI:!{=@!$#y+!'_B'f@fGO7SI!$V$-!&8V\BteQBueQ!'\/6BxQB{Q!'X\-!'W8C!'Vu%!'T&K!zE@!yWE!'Rm,!xHdC6Q!wSCQ!w;jC8eQC9eQ!'P[6C<QC?Q!'M0-!'KdC!'KI%!'HVK!w;cH!w;nI!w;~!w;2KeQCLeQ!'E/6COQCRQ!'A\-!'@8C!'?u%!'=&K!w;c[!w;n\!w;~!w;2^eQC_eQ!'9[6CbQCeQ!'60-!'4dC!'4I%!'1VK!w;cn!w;no!w;~!w;2qeQCreQ!'-/6CuQCxQ!'&\-!'%8C!'$u%!&~&K!w;b!&|m,!w;dD3!w;~!w;1D5eQD6eQ!&z[6D9QD<Q!&w0-!&udC!&uI%!&rVK!w;cE!w;nF!w;~!w;2HeQDIeQ!&o/6DLQDOQ!&k\-!&j8C!&iu%!&g&K!w;cX!w;nY!w;~!w;2[eQD\eQ!&c[6D_QDbQ!&`8-!&^lC!&^Q%!&[^K!w;ck!w;nl!w;~!w;2meQDneQ!&XJBQ!&VX$Q!&VS+!&90%2!&V<02fQ!&V<-I<Q!&UoMQDyQ!&Ub9!&UU4!&UM'!&UE'!&U5'!&U,'!&T}'!&TuK!&T`'!&T+B!&St'!&SK'!&SC/[O1Q!&PVMI=Q!&MW$EDQEFQ!&?1$ELO9SI>QHmQ4CQ!&=n3!s@$O4SI?O!&=n%Q!&=i1!wD%!&=K/I?!&=K$Q!&9a<QEZQE[QE\QI>O1SI@!&9D7QE^QE_QI@!#lF$fO3SIAQ!&8h3!&+h0[QI>!%}C+!&8H6QEe!tE&BO2!%{H%!4mA&Eh!sA&CO!&89HEjQ!u40IAQ!&7pC!to-!&7p8!tg-!&7p&!t_:!$ob8!&7GE[Q3CO7SIDQ!&3RFEq!u\5!&31B!wM/!&317!u\-q!u\;!tN'sQI@!&2v,IAQ!&2_C!tN/!&2D7!tN-s!tN9!v|:!&1s,IDQ!&,~@EzQI@!&,k,IAQ!&,W@E|!u00!&,D7!u0-|!u0;!t<+!&,,?E~!t</!&+W8!t<-~!t<7!vD9!&+--IDQ!&$<@IAQ!&#}@F5!tv0!&#j7!tv,!&#j'!tv2!sz26!sz0!&#<7!sz-6!sz5!up:9!up1!%zyHF;!t\0!%zf4F<!t\/<!t\6!%pD$FBQFCQFEQ!%f6-FGQ8EQ!%e~+!%eP$!%d}$!%d`-!%dV%[O1SIEO3SIF!sB-UQF|O3SIGQFZO2SIHO2SIIO2SIJO2SIK!%cw$F`QGMQ!%Wz-!%W,,!%-3&c!%-3/I=!%Vh-QGTQ!%VV&GVpB2!%UyDI=!%Uy-QGWQ!%Ug&!%U7II=!%U7-QGZQ!%T}&!%TMII=!%TM-QG]Q!%T;&!%ScII=!%Sc-QG`Q!%SQ&!%RyII=!%Ry-QGcQ!%Rg&!%R7II=!%R7-QGfQ!%Q}&!%QJII=!%QJ-QGjQ!%Q8&!%P`II=!%P`-QGmQ!%PN&!%OvII=!%Ov-QGpQ!%Od&!%O4II=!%O4-QGsQ!%Nz&!%NJ@I=!%NJ-QGvQ!%N8&!%M`SI!|3+J!v|4!%M`&GyQGzQG{O6Q!%M8-!%LzB!#Ix/!#KO+@Q!$uY$Hd!$u@$IL!s:&!s/]!$H_B!%L&C!%'pV6k!%'e1!#qYC!4MbxF!'&o0!$ud/H4!$+Hk!x;8!#r@$1!#r@2!-|I%2!#?n$B<f!4F7+6@!,r[,!%%@-7?QI4O2QI5!s9+I7!/:H&Ht!$]o%6C!%&a&f8!%JWE!s+/!#Q+6!$tI;!%Jl@NfTfU!%Jp3!$tI/O8QH5eQ!%JX5I!#9L'N!}$4!%JX1QH7!%HK%OQ!%I@1I!#9Q'P!~y4!%I@1Q!%I9,!%Ho-IFQI!#9V'R!sl4!%Ho&IEQ!%Hh'IEO2SIMO6QIF!~g&I!%F$/IE!%Bo'I!%Bo&IE!s=$eQ!%H^2IG!%H^+!%HM1I=!%HM+HEQHFQHGO6Q!%GF-Gh!%G353C!%G38HIQ3C!%FZ&g024LQ2a!%G@$Q26O2SINQ4D!{<'^!#O}%HC!%@[$Q4DO3Q2p!&au%IO!{O&B]!sO,!&f]$4D!zT'SIPQIO!sF,3!5G5'!sF%g03F<!t,%!&fI8!tz$!+cm%!tg&IP!zb$\!s+$Gf0!u4%!#6l/!#[-2!'?|DHh!#4EC!$lo,I!#3UI!#37'!%UU$!#~B45Sf!$A6+!$8'4!}d'!#}n'fOfV!&6#%!|q'!+]V$SO4!w+&4DQINO3g0271!'1o&a!xo&!%L|&f0!%Lt@!y=,?!%Lb%3CO2QIN!zy+S!%Lh33C!%Lh$!%L^DI=!%L^-QHLQ!%LL&!%KeN!#ST$eQHOQ!%J52!s+$!%J,%!s+$!%I}i!s+$!%Iwc!tl$!#B{$m!s+$n!s+$!#BL$!5N>$!'<c$!%IDEHS!%IDB!s+$sf0O1n10212?12101021112l1!|P$2!0GC%!,/a$!0$qJ8!/zh5!tg,!3\;97K!s/'N!s/'T!s/'X!s/'[!s/'_!s/'b!s/'e!s/'!~B$1!&L>U:!&L>:!vd<212Ti2v4BRf!#FO$vi2w2E!x6%wi2x2V!s2%xi2y2R!s2%yi2z3P2'!s3$zi2{3U2!}n%{i2|3U2!}m%|i2}3U2!+he$}i2~3U2!wS%~i303U2!st$30i313U19!s3$1i323U18!s3$2i332U!s?%3i342U!s>%4i352MF!s2$5i363HfPpB0136i373Hf!zd$37!zd+0!{29i383Hmf!sS$8!{97!sS193HF!sS%9!sSE:2_H!sR$:!sR?2!sR$;4Hmc!vk$3;i3<4Htt!s4%<i3=4Hsp!s4%=i3>3BLd!s3$!#?p$!~k$3>i3?3BLc!s3$?i3@3TD!}9$3@i3A3Cpb!tX$Ai3B5C594!ts$3B!v=EC5C5936!sU$C!ujED3C1!sS%D!sSEE3C!tW&E!sS=i3F1a!u@$Fi3G3_H!zy$3Gi3H2M!xa%H!t9EI2M!y$%I!sREJ3_H1!sS$J!sSEK3_H!u:%K!sSCp!xzD!sy%L3Har!sS$L!syG2r!#7W>213F!tG%i3M2HD!s2$M!tSEN4HPB'!sT$N!sTEO3HS!sS%O!x8?P3HL!{/%Pi3Q3Hpd!sZ$Qi3R3Hb!za%R!zRES3Hbv!sS$S!sS=i3T4HBI!t=%Ti3U5Plens!s]$Ui3V4Plen!s4$V!t@EW3Pdl!sS$W!sSEX3Pfc!sS$X!sSEY5Pb!%`[%3Y!uD?Z3HP!uC%Zi3[2HB!s2$[i3\3HPu!sf$\i3]2P!zy%]i3^2P!|:%^i3_3P1!s3%_i3`3P1!sL%`i3a3P1!{#%ai3b4reg!vB%bo").
Qed.
End Walk.
End FXG.
