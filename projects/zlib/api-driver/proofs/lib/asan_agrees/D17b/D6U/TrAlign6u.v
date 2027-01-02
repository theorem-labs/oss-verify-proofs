(* reloc14 4ab769061685f562aec5e4a9d6ac2221 *)
(*         (Part D, unit E, E8b,           ): _tr_align on the dsl image (D6U, set 15) as a callee contract in the trees
   framework of TrSmall6u / TrApi6u: [tr_align_run6u] (the shape of tr_flush_bits_run6u) and its proof
   [tr_align_run6u_ok]. _tr_align is a leaf: send_bits(STATIC_TREES << 1, 3), send_code(END_BLOCK, static_ltree)
   (code 0, length 7: the compiler folds the code), then a tail jump into the local bi_flush (+_tr_flush_block+0x1f4), whose walk
   [bi_flush_run] is TrSmall6u's tr_flush_bits_run started one instruction later (_tr_flush_bits is `j bi_flush`). *)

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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u TrSmall6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_TrAlign6u () := KReplay.lz_vm "#$nAI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uIG1C9!u#T2E17BitsLib2BRC!uhU4D17b3D6U6Segs6u8s6u_segs!x6>Z02C!vze9SendModel4BINVC56Stdlib6ZArith6BinInt1Z2leC!x8r:ds_pending!t%f5T!s<$bi_flush!zW25Logic2eq00C8!t:UPropExec4getrK!}5D1K!tL74True01C!se@4BvWf!zAY:SymEx2Expr2zw!{,a3BRH!va83and!#3e?Z01!y[<3add!tfY8DSLayout8dsl_SIZE!t3=pow!t3b=p!zW'_buf!ya9or00!t5Y6MemRel;sub_franges!zl:x00I!zlU6CatSim6msteps!{Wbmkst!#5#e7s6u_rom!#8~;4bool!vp[9!{`%Tac6reg_in!u$_7TrApi6u9FB_CLOB6uK!u'A2!#5or;ds_bi_valid!t&s9!t&%buf!#89=t!v^g6ubt_S8I!#31>0!tS<6modulo!tWm1!sqg7ubt_pb!srh8ubt_win1!#5hbp_window!{[hubt_strm!tdc6p!sm$!tbp8!#:r`6BR_out!uOb;dsl_scalars!sqb:dsl_arrays!#CPfTreeM!s0$tree_len!toc9dsl_pendA!#;0_9!s7$!wB]!sm&6mappedC!#?}7notK!#KRB2!yVa8BR_cells!u<`4cell!ty<3nat!#N9-!sE71!tN`5!u9%!z-e6ZIface7arr_get!#:Gr>!#J<+_buf!#3O^9TrSmall6u8cell2_hiC4!#9n%9micromega9SatDivModCZ_mod_nonneg!s,&!#:G;>pow_pos!sN&I!#Ip<!#;3<:pow!sf&!#?R<list01I!u/5:ZM!s1';!t#%!v>$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#37<!v>%!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#S472eq!#SN3!#HH21!t:A=!t:0C!{6<4find!xmF!wPF3!#N'^3rdn!#:cC1!#^/:?!s<26BvBase=bytes_le_to_Z!#S<<div!y<I1!#<o78eq_ind_r!t0<=mod_pos_b!xb%!wT;1t!#Y693and!#V[=7div_pos!sG<Bdiv_lt_upper!tT<!x?25!vP=mul!#L,<eq_dec!#4f16Specif7sum!#RM%!#C}e!#`O+upd4!#=oqs!#=og!sx&5wrap8!vR<4land!vp=shiftr!t\m6wrap16!{486!{4%!#BGX:Bits!wX$2=!#bm&_eq16!#?[Bdiv!#?[0!#>KA2K!#5U?!#>K/2!~;D5Psatz06!sOK4!|K>3Pol!}|/!#UQ53!t6K!u\O1!#3]?3!t_,5Lists7ListDef6Forall02I!#H$X!#\m$8sidecond!#aO[!sn'c_denot!#^Kb3mkEC!#Ji;app!t/c2F!#`?c3F0'K!w<i1K!#ri?5Instr;branch_!sX&!~?Y!#k/+4e!#B^$!sni!u8U!tHk;!wJj5!u8T5!u8j3!snj8!snj=!vpj3!sn`6region!{P[!t\46!#GME7!#Rb75False!#5qZ!#u2-ed!#XO_<cell_read_at!#?U<of_n!sF>9mod_small!#=l5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#H|8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#UA;3nat!#Y:=4lxo!#KC<3ltb!v$85proj2!xu=ltb_ge!sFAlt!{|F6!#L#<add_0_r!#~W@;bv_unsign!{f[!#<c+9symex_ret!#AHB1!#@X_9scs!#@Yh=!t^%_o!|V%!stb7pins_ok!#\E<prod00I!#8Yh0K!t6A1!#5jdv!v2d8vb_goa!#iTZ!so-f!soj7rg!so$I!#;Gf!#Ha`7flat_ok!#Gt<s!#P<Z!tv'sok!t/@fst!#[@J>Riscv!sE+8store_ok!wWc>!#3=$!su'!#=}2Peano2l!#i_54Znat5Nat2Z6inj_le!#8YA7!#;{%!#6v<to!#=5?3sub!{/d!z>&!{/d;!vV&oundC<!srT!#o--Align6u3FXG5Walks2bC!#Ca_9sym!$AA%1!|wasentry00K!slg!tZa!uK-!~Va3run!xld!uH$!t]%!~=<6length!$/S=N00!#>_@5bv_eq!#5=`regs!#3/[!x1+_reg!#8Ldchang!#@zd7sr_pi!$%AZ!uJ&5sr_i!#8/ainv!vyc4s_pc!sh`9mem!#Bp^!v-+_log!#oRU7CatExec6wbytes!#o2RZ_to_le_!sc%!u8X!#B|-zw_u!slY!$+B&=BR_st!$KMm!$=_0se!t&+!#niD4!uAa8!uA&b!u<s?!u<-_buf!tua<!tu%!$?j%!tyr:se!t%+!tt`>!tt+!$Bdw<!tv&!t'$!#|,9x!$W1b7BR_eqst!sla:upd4_congrC3!#:^$7tactics<f_equal_help!#r7l3ar!#s,m4parr!#s';sym!$3`h:w8_land255!swi7w8_hi16!#<-b:!$M$$_sub!#I''!#H<%:!s,%_dec;Z_le_gt_dec!#Hc;2g!ybZ!#vP,<!#vP,8!#h;S3!sXT4!#g5i<!#:Lc6szwrap!#=N\AuxA!sj%64_32!#cD%!$;^hshr8_div!tl`>!tl%!ti+!zxb6NoVals!$-TH!#~F,7!#Q;%?Relation!#fH+flexivity!sTEBPreOrder_R!s]&!#a|<;le_preorder!#]&;:comparison!#\@=!sL/2!||d9upd4_self!}op0".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* ------------------------------------------------------------------ *)
(* the contract                                                        *)
(* ------------------------------------------------------------------ *)

Definition A6U_TR_ALIGN : Z := AddrU.f__tr_align.
Definition tr_align_run6u : Prop :=
  forall (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word),
    BRH F S p PBL -> ret_ok ra -> BR6u F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_align ds) <= PBL -> UBT S p ->
    getr regs 10 = zw S -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_TR_ALIGN) mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ BR6u F mem0 S p PBL m' (tr_align ds)
      /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).

(* ------------------------------------------------------------------ *)
(* the model                                                           *)
(* ------------------------------------------------------------------ *)

Lemma tr_align_eq : forall s, tr_align s = bi_flush (send_bits (send_bits s 2 3) 0 7).
Proof.
  intros s. unfold tr_align, send_code.
  assert (E1 : arr_get static_ltree_fc END_BLOCK = 0) by (vm_compute; reflexivity).
  assert (E2 : arr_get static_ltree_dl END_BLOCK = 7) by (vm_compute; reflexivity).
  rewrite E1, E2. reflexivity.
Qed.

Lemma sb_nb_0 : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> sb_nb s 0 = ds_bi_buf s.
Proof.
  intros s H. unfold sb_nb. rewrite Z.shiftl_0_l, Z.lor_0_r. rewrite wrap16_mod', Z.mod_small by lia. reflexivity.
Qed.

Lemma bi_flush_pend : forall s, 0 <= ds_bi_valid s <= 16 -> ds_pending s <= ds_pending (bi_flush s).
Proof.
  intros s H. destruct (Z.eq_dec (ds_bi_valid s) 16) as [C1|C1].
  - rewrite bi_flush_eq16 by exact C1. rewrite upd4_pending. lia.
  - destruct (Z_le_gt_dec 8 (ds_bi_valid s)) as [C2|C2].
    + rewrite bi_flush_eq8 by lia. rewrite upd4_pending. lia.
    + rewrite bi_flush_eq0 by lia. rewrite upd4_pending. lia.
Qed.

(* the second byte of a 16-bit store, as TrStored6u.byte1_eq6 *)
Lemma div_mod_byte1' : forall e, (e / 2 ^ 8) mod 2 ^ 8 = (e mod 2 ^ 16) / 2 ^ 8.
Proof.
  intros e. rewrite <- !Z.shiftr_div_pow2, <- !Z.land_ones by lia.
  apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec, Z.shiftr_spec, Z.land_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8), (Z.ltb_spec (n + 8) 16); try lia; reflexivity.
Qed.

Lemma byte1_eq' : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof. intros e nb E. rewrite div_mod_byte1'. apply byte1_eq. exact E. Qed.

(* the 3 bits' carry when they flush: 2 >> (16 - bi_valid) *)
Lemma srl2_val : forall b, 14 <= b <= 16 -> Z.shiftr (wrap16 2) (Buf_size - b) = b - 14.
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma srl2_eq : forall b, 14 <= b <= 16 -> zaluw ALU_SRL 2 (0 - b + 16) mod 2 ^ 16 = Z.shiftr (wrap16 2) (Buf_size - b).
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma s2_binv : forall PBL ds, BINV PBL ds -> ds_pending (tr_align ds) <= PBL -> BINV PBL (send_bits (send_bits ds 2 3) 0 7).
Proof.
  intros PBL ds (Hbv & Hbb & Hp) Hroom. rewrite tr_align_eq in Hroom.
  pose proof (sb_nb_range ds 2) as Hnb.
  assert (HB2 : 0 <= ds_bi_valid (send_bits (send_bits ds 2 3) 0 7) <= 16 /\ 0 <= ds_bi_buf (send_bits (send_bits ds 2 3) 0 7) < 2 ^ 16).
  { destruct (Z.le_gt_cases (ds_bi_valid ds) 13) as [A2|A2].
    - rewrite (send_bits_keep_eq ds) by (unfold Buf_size; lia).
      destruct (Z.le_gt_cases (ds_bi_valid ds) 6) as [A1|A1].
      + rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) by (rewrite upd4_bi_valid; unfold Buf_size; lia).
        rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb). rewrite !upd4_bi_valid, !upd4_bi_buf. lia.
      + rewrite (send_bits_flush_eq (upd4 _ _ _ _ _)) by (rewrite upd4_bi_valid; unfold Buf_size; lia).
        rewrite !upd4_bi_valid, !upd4_bi_buf. change (wrap16 0) with 0. rewrite Z.shiftr_0_l. unfold Buf_size. lia.
    - rewrite (send_bits_flush_eq ds) by (unfold Buf_size; lia).
      rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) by (rewrite upd4_bi_valid; unfold Buf_size; lia).
      rewrite sb_nb_0 by (rewrite upd4_bi_buf, srl2_val by lia; lia).
      rewrite !upd4_bi_valid, !upd4_bi_buf, srl2_val by lia. unfold Buf_size. lia. }
  pose proof (bi_flush_pend _ (proj1 HB2)) as Hp2.
  unfold BINV. split; [exact (proj1 HB2)|]. split; [exact (proj2 HB2)|]. split; [|lia].
  assert (Hm : forall s v l, ds_pending s <= ds_pending (send_bits s v l)).
  { intros s v l. destruct (Z.ltb_spec (Buf_size - l) (ds_bi_valid s)) as [T|T].
    - rewrite send_bits_flush_eq by exact T. rewrite upd4_pending. lia.
    - rewrite send_bits_keep_eq by lia. rewrite upd4_pending. lia. }
  pose proof (Hm ds 2 3) as M1. pose proof (Hm (send_bits ds 2 3) 0 7) as M2. lia.
Qed.

Section Walks.
Variables (F : franges) (mem0 : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z) (ra : word).
Local Abbreviation PB := (p_pending_buf p).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HUB : UBT S p.

Definition bC : cfg := CFG [] [] [EVar 1%nat] [] [].
Definition aC : cfg := CFG [] [] [EVar 1%nat] [AddrU.f_bi_flush] [].
Definition VB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 17)].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto ].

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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
Local Ltac ob_fbq := fail.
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
Local Ltac run_c C fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_c_open C fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* ------------------------------------------------------------------ *)
(* bi_flush (+_tr_flush_block+0x1f4): TrSmall6u.tr_flush_bits_run without its jump    *)
(* ------------------------------------------------------------------ *)

Theorem bi_flush_run : forall mem ds regs,
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (bi_flush ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_bi_flush) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BR6u F mem0 S p PBL m' (bi_flush ds)
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TrAlign6u ()) [] "#5[Vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1S1=pB1!t@$>g002]S1?g004=Q!tH$4iS1@!t?$!t7&AO1S1BQ1:O2S1Cg005NS1Dg006OS1Eg007[S1F!tz1@Q!u44!s;-@!s+'!t0&GO1S1HO1!s$/S1IO1S1J!s<3KQ!t:6@Q!sO5LQ!tc9@Q1I!sR1O1S1Mp,1Fp,4mem0p,1Sp,1pp,3PBLf2f1O;g0089S1N!s:'O2g009KS1Og009gS1Pg00;BS1Qf!uK$!sN%!sL$<TS1RQ!wX$<nS1Sf3g00=oS1TQ1B!ts'!w'$UO1S1Vg00>RS1Wg00>nS1X!sL$VO2dO3!sv$?QS1Yp,1SO1O3Q!t%$Q1Sf4Q!sw,3O1Q1WQ!sb&!s7%!sg&p,2raO3p,3HLbg00@U!up%!ui/O4g00AWS1ZQ1ZQ!uY$B2S1[!tC$2S1\!s:&PS1]p,1Sg00BmS1^O2S1_g00D5S1`!uP'!xR&a!s6$@!s%1!sB&bO1S1c!s2%dO1S1eO2S1fO2O2S1gQ!tU'Q1[g00DRS1hp,1pO1O2S1i!s?$]Q!s:'!w?'S1jQ1fO2S1kO2S1lQ1Zg00E_S1m!sX$_!sX+O2!s7$j!uT%O2S1n!sS%F9S1op,1FQ!u]%!yg-U!t{%pO1S1qO2S1r!sC$!}E$sO3!t~$!sa:!zs/!s2/!xp$t!s~%u!zU'vO1S1wO1S1xO1S1y!s<%zO2S1{Q1a!t8A@Q1w!{H,|O2S1}!sE$4O1S1~O3!s`+!vZ13O2!u~$20O2S21O2S22g00GBS23Q1CQ1CQ23Q1>!s%$Zg00G\S24Q!~j$H_S25p,2fxf9!zO$9!uq1!uk2@!s;-pO1!s$;S26Q1WO3S27f;g00I`S28O5Q!t9'1!{<$f0Q28O5S29!v6&DQ1EQ1KQ1LQ!~??0Q1Qf:O1O!#6'$BO1S2:Q1Rg00JkS2;g00KKS2<f0g00LRS2=!}>$M`S2>O3S2?!};,3f!vM$@Q1Sf;f1O2O3!#6j$i201rpB1120O2O2i212m'pB0121O2i221R!s3$2O2f0Q1gQ22!u8$lQ21Q!w<7Q!w7$!uw+=Q27f?!uu$Q!uuX>!uu$2:Q!uD+!u;%?!u;/!u6,!u0'!u'/!tz$1ZQ1nQ20!u'GAQ27fC!u'^B!u':C!u'MnQ20f@Q!#8#'CO2!#3v1N@S2AfD!#3-&!s2%!{;$6O1S2BO2!sY4O\S2C!sY%g00Q6S2DQ!s7%Q1`Q1aQ2BO2S2E!sa+OQ1[Q1P!t4,!s2%!#4z&!sN$!voFFQ27fH!vo^G!vo:H!{=%F!vrI!uG'2AfF!vU-FO1Q!vM5Q2C!tE$2Q!vC%GO1Q!v86G!v8-G!v82!st2H!st-H!st9H!st-H!st/!w+GJQ27fL!w+^K!w+:L!w+%G!w+RCfJ!uh-J!uh9K!uh-K!uh/g00QR!tt-HUBO3!#5S$R]S2Hg00S;S2I!#9R$sO2S2JQ1[O3g00S[!s_42DQ!#>f&g00Tf!sG9!#<j,S2Kg00V2!sO9g00W?!sQ'g00XG!sN<YUS2L!sQ-Z!tk51RQ2HQ2IQ!sO'!uG&M!uG'[i!x5ISfRfPO<!#;D$\nS2N!s^/fS!sU'fRO8!sK%^9S2OQ1E!sB%fRO4!s>%_CS2PfRO1!s5%`ZS2Q!sM'p!sM,acS2R!t^-fS!z6$g00bjS2S!s|%Q1^!zL%2SfS!#=k3!#EX$cnS2T!z4$=!sq'0O1g00dGS2UQ1<O1S2VO3O1S2WQ!sQ'fUf1O1Q!s?%!#:o&31x!z`$!#>m%!s$'!tO$!v-1T!v-+S!v-$Q!v%%!s=$fS!uZ$Q2PfS!u|$Q!uw%T!sV&!sC%!ur0T!u\+T!um3T!um7Q!u@/V!u@4!u;5!~dGUQ27fW!~d^V!~d:W!#:[K!w+2V!w++U!w+/W!w+$V!w++V!w+/W!sV$V!w+7W!vs+W!w+3W!w+DY!w+G!tq+X!tq$W!tq+W!tq/X!tq$W!tq7X!t`+X!tq3X!tqDZ!tqD!xuGYQ27f[!xu^Z!xu:[!xuM!vb$Z!vb$Y!vb+Z!vb/[!vb$Z!vb7[!vQ+[!vb3[!vbD]!vbE!t\%[!t\/\!t\$[!t\7\!tK+\!t\3\!t\D^!t\B!x>G]Q27f_!x>^^!x>:_!x>MPf]!vM/_!vM$^!vM7_!v<+_!vM3_!vMDa!vMC!tP+`!tP$_!tP7`!t?+`!tP3`!tPDb!tP@!wuGaQ27fc!wu^b!wu:c!wuM!vA$b!vA$a!vA7c!v0+c!vA3c!vADe!vAA!t;4d!t&+d!t;3d!t;Df!t;>!wTGeQ27fg!wT^f!wT:g!wTM!v+0f!us+g!v+3g!v+Di!v+?!sk%h!s|3h!s|Dj!s|<!w$GiQ27fk!w$^j!w$:k!w$MSfj!um3k!umDm!um=!si%l!siDn!si:!vVGmQ27fo!vV^n!vV:o!vVOn!uZDq!uZ:g00d!#KbIpfofm!#Kb&f0S2XQ1EfpQ1rg00g2S2YQ!s%7g00gQS2Z!#_U$[O1S2\O1S2]O1S2^O1S2_O1S2`O1S2aQ1PfoO1O5!w0$!t/'!#b^$!#X&$bQ2a!#OL+!sN1{Q2[Q2C!sh6}Q2]Q2A!s@%g00h0S2c!sB&!sr&!#iV'2YQ2Z!vh'g00i3S2dQ2Hg00jES2e!sk$2O7!#:m/!t7$qQ1r!tm$Pf!tk2qQ!u/=q!u/,!s@5!u/'!s@%!u&%q!u&BQ!t}$Q2e!s\$!tx+!{5GrQ27ft!{5^s!{5:t!{5M!uq$s!vi,r!v31t!vi>t!vi,s!s@4!vi's!vi-t!viLs!vi0!s~+u!t\>u!t\,t!s@4!t\'t!t\-u!t\Lt!t\,!xEGvQ27fx!xE^w!xE:x!xERw!vM>x!vM,w!s@4!vM'w!vM-x!vMLw!vM-!s|+y!t>,x!t>1y!t>,x!t>-y!t>Lx!t>'!wcGzQ27f|!wc^{!wc:|!wcR{!v/,z!v/1|!v/,{!v/-|!v/L{!v/+!sz+}!sz,|!sz-}!szL|!sz%!w%G~Q27p+01A!w+]p+01@!w/9!t$$!w2Q!st$!uw,~!uw,!tu%!uzJ!tc'2O7g00kd!sf&B!x7$C!sq$O1f5g00m3S2fp!#eA+gQ1\!#fC&!s7$h!#ft&JO2!u<+000S2ig00mdS2jQ1aQ1eO2S2k!#eD&aO2S2l!so'e!#gS$1[Q1f!sl3m!sK'!sY$ng00nLS2og00nhS2p!t&%f1O3pB0000i242Ha!vU$4S2qQ2nQ2o!si'!t'/!sF$rQ!tl%!#>a$sQ!ta+2B!ta+2E!ta3t!s|&!tL%2B!tL,!tF'u!tF0!sh0!sF$vQ2f!#fr2w!sT'!#gZ'Q!v{,M!tR3x!#??$oLS2yg00olS2zO1g010XS2{Q!s3&18S2|Q2!#p<%}g011VS2~Q2H!sE$24S30g012XS31!s;'3CS32g013bS33Q33g014BS34g014bS35Q!sQ&Q32Q!sG$Q!sB$5FS36!sB;jS37!u#$16US38Q2HQ1[O2S39g0178S3:g017_S3;!sA$3O2S3<O4g018BS3=O7S3>Q!t,9Q!t$$Q3<g018bS3?g019IS3@!s<$!t9%aO2S3AQ11Q16O1O3O4Q!s{%BO7S3CQ2UQ33O1Q!uS9Q!tJEQ3?!t:'!$&51!s%58O1O1S3D!$#933EO1S3FO2!tm+GO7O8g019l!tL,4O2S3Hg01:Nf0f2g01;@S3IQ2;g01;ZS3JO2S3KQ1R!s9%<:f0f2O2Q3JO3dg01<f!wE%f!v#$S3Li254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!{R$8S3M!su$!#r8%f0O2S3NQ2Df0!{^$S3OO2S3P!sH,1O2S3QQ2Df1Q3FO2S3R!|,08S3Sf0!#45%HO1flO2i297__arith!tS$9i2:7__sat11!s7$:i2;!s7&2!s7$;i2<!s7&3!s7$<i2=!s7&4!s7$=i2>!s7&5!s7$>i2?!s7&6!s7$?Q2gQ2iQ2kQ2mQ2qQ2rQ2sQ2tQ2uQ2vQ2wQ2xp-0Q2HQ2y!}&$Q!}2&Q2}Q!|v&Q30!yR9!z';g01=ES3T!sE7f3O6S3UO7S3V!zu,!z[@9Q!|l$=iS3W!zl'!zi%zO2S3XO3S3Y!z1+ZO8Q3HQ3L!x|%!xp%!xg%!x_%i2@4__p!xm%@S3[!uw&1ZQ3N!xK%!#8o']f1!t4&]O2S3^!xT/!s+$@S3_f0!sU$!$3\;!s+%u!|=5`O2!$5g$3ap,1Sf}O!xX%9!y$%!xu%!xj%!x_%!xT%!xI=!#:G$F!}Y$S3bO2S3c!#8a+3b!#:D+`Q1a!s7$S3d!#7@13e!#8l/3b!#8l33f!#8l/!sh0!sF$g!y|~!y|'U!yLB!yA13`O2O3S3hQ3:Q!#6Y%!#6N$dO1O3S3i!yW+jO7S3k!zZJ!t4%YQ3AO3S3l!t+19O3S3m!t#&!zUC!zM'n!zM+f1!yn%f0Q!yA-oO2S3p!s@%Q3]Q1aO2!wI3!zZ+qf0Q1\p,!#C1$@!yvOi2A!#3R%7!s7$Ai2B!s7&8!s7$BO8Q23Q2{!#{%$3rQ3rQ1ZQ1RQ1;Q3rO1S3sg01>LS3t!#B~%CQ1YQ1]Q1{!#Cf&O2S3u!#Cm+O4g01?LS3vQ3r!#72$wO!$#M%g01?nS3x!#|M$1@kS3y!#6d%B!#D_$3DO1S3zO2O3O2i2C2bs!vu$CO2!#5`F!z_C!z-N1!$B8$!$>\$3{O2O3g01AHS3|!yK-!sQ+!v#&}!#=p'!yBA!s]$R!s+$!y4${O2!vt$]f0!#4]%~!s},O3!y&%f0p,1SO1!xqM!t2+p,1S!t4$S40Q3u!uB%oS41!u?$u!vV$3Q!xp/3sQ!xc+FQ1!#z[%!xR'Q!xC,Q!x>%Q!x9+EO1Q3zO2S4!x4$!x-'i2D1z!s3$Df1Q40f0O6!tC?EQ1YQ40!tDKD!tD&!tA/g01BM!sF0!y[I!yX1g01C4S43!yO%!ybI9!#Bm+!v%%4!y,B!#7}%3zO2f0!xO/S45!xRA!#Ov%!#Hs$I!v+2S46!#9%$46!v<%2g01CRS47!sX&42O2S48!sI$2!sY&9g01Cm!x<0!vVCf!sT&J!tF+:!ta'!s>'!$6%%!uZ%S4;!u%3L!x/'!#:k04<!#9ub!#@4,>!#7jI4=!t=&3\Q3Q!#7>54>f0!$8k$p+01MO!$8n$!s5,fq!#7PN!s+$A!w&B4:Q4<Q!x|C!sq%S4?O4g01DN!x413zQ4?!t6H!#>1{BO7S4@!#=3I<Q3?g01E:Q2HQ44Q44!#6^'!x8I!#<y-3OO2S4AQ2Df1g01E]S4B!v3%!z30!xS+!#DD%[!xD,!xPcO5!#{R$48Q49!}A$F:Q2Ap+01!$CO&g01FZS4C!#5<%!sC03S4DQ2TQ4!$FQ$!sK2G!sK+E!sK$EO!$LTFp+01I!#\Q%K!#\Q`J!#\Q<K!#\QK!uH/H!uH+F!{&$!wU$P!t<&IO!$[X,Q41Q1?g01G:S4G!t[$g01HLS4H!yP$!s+$!#\b$JO1Q1P!s0&g01I^S4Ig01JnS4J!#4t,1!$YP'd!#Id%4KO2O1O4Q1]!sh,!#>;,4LQ!sp$KLS4Mg01KlS4N!#5V,!#Y\$!sh'4L!sa,Q1[Q1[O5S4OQ1?!w|JL!w|&N!w|,S4P!x#Pf2O;S4Q!wz9N!wz5S4R!w}7i2E1d!s3$Eg01M=S4SQ1?!y+,!s3$OQ1Pf0!wy,!sV%S4Tf0Q4Og01MY!sU$!#9`JO!#8}%!}Z0O!wO%UQ!#9U4Q!#9U7g01NhS4V!sK&P!s{7P!s{%W!s{,!#?['R!#;5'X!s~1!#6>'!s%%!z=$!s%&g01OYS4YQ2zg01P9S4Zg01PeS4[!sD%QNS4\!s1%R!#]I%RXS4]!y~+^g01S6S4_!sw$^O2S4`O3Q!s6&ZO2S4aO3g01S_S4bO2!#7g&O3!#@a,TKS4c!|'$!s+$!#`2$2O2S4df4!s;04O2S4ef3Q!#A9%O4O4f1!s4,S4f!#8^C!#84B|!#Ac%2BO2S4g!#O1&4h!#8w+!t$W!#Be$!#``$U!#]l+4i!s}D5!t<Y:!t<'GO2S4j!t?+kQ!#YC96O6O7S4l!t_[!s|97O6S4m!w=E:Q!w2-nO7!v5~!v5%!yb$o!tA+p!u7;8O6S4q!t_-4hO8!s$'!#[dBF4__x!#3g$Fi2G4__x3!s4$Gi2H4__x4!s4$H!#>a$i2I4__p!sV%Ii2J4__p!sV%J!}w8!#:B$f0!#::%r!#I1$!|5%s!#bC+!s6$tf6O2S4uQ1Zf8Q1Of3!$ZM-!sN$5O2S4vf:O2S4w!t&&5!t&&x!#3Z-!s+8!#@<&F!s+$G!s+$H!#@N$!s+$I!s+$Jf0Q3a!#5+&Ap+01SO!$X-'!s5&!#FA%!#m%&!s>+!$-@$!s['f:fqfwf{p+01IO<!#A9R!s+$!~C$yO6!#=g%4O!#8e+g01TiS4zg01UJS4{g01VRS4|!#O{%Lg01WXS4}p!#=z%X\S4~Q2HQ4YQ2H!ty$!s0$!#t5+!s5&Pp+01K!s6+!uT%!s6-A!s6'2y!zM$O3!s$'!sH&!#8C'KO!#8s%!sP-g01Y9S50g01Z<S51O4S52O3S53g01[@S54Q2>g01\HS55g01]:S56!$341!s%^aO1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5Og01^BS5PQ1[O!up$QQ4YQ4{Q!ul'_JS5Rg01`<!#B5&3O1O1Q5OO2S5SQ!sa-T!sa%g01aDS5UQ5OQ1|Q2]Q!vM2!tI%VO1S5WO1S5XO1S5YO1S5ZO4S5[!tP/Q5RQ5ZQ5PQ2!uc$\O4S5]!sH'!t2%qQ2aQ56Q!st%^O4S5_!sH02B!sH'!tC$`O4S5a!sj1zQ2[!sH$!t[$bO4S5c!v$2bLS5dg01c>S5eQ5`Q5^O2S5fQ!sw%g!u,15g01dFS5hg01eNS5i!vH'Q5`O2S5jQ5iQ5f!s<$!#Dz%1S5kO2S5lO2S5m!vx/n!t&2!tL$!sE,o!w?+fVS5pg01g^S5q!uq&1!$sv1v!#i|,5rO3S5sQ5qQ5fQ!#{n$3S5tO2S5u!v@03{!x+$ZO1!x=&!wx%vO1S5wO4S5x!tr1dQ5e!uV$!uI$y!vC&z!u?4hQ!v%&y!sQ&{O2S5|!uU/}!s['!u^,hd!yk'!$=7$5~O1S60Q2yQ4{O1O3S6!s'$2O3S63O3S64O3S65O3S66O3S67O3S68O3S69O3S6:O3S6;O3S6<O3S6=O3S6>O3S6?!#FRJ!#EU&S6@Q!#EF-!#FC'!#EF&!#Xr16AQ!#FA'!#Ff&S6B!#FD/QO1O2S6C!#FD5S!sY+D!t#3E!#e-H!#Bz\<!#>J&6F!#>&&g01ilS6G!szV!#Dx$9!#Uy&6!#>jBS6!#=j$D!#y-&6I!#<p%1!$i5%1jPS6J!#<c4S6K!#ee$fuO2!#;KX!$Ex%2Hg01jmS6LQ52!#5i$6MQ!s4&!{#&2S6NO3O1eQ!#;P+!sF$QO4eQ4z!{@$3Q5TQ6>fm!#SK%!si&SO2Q6NO3!sb4T!sb1[Q6=g01l1S6O!sN+!$1]&!#;c'!s0'f;Q!#gc$!sB-H!#Tl/LO1f0O!#B#$D!{hB6@Q6AQ6BQ!z/K!xtF<!#kOGS6P!u/+f0!u#%!xN%Qf0!u@&TO1!#k;N!xR1I!v@-!#w[$4BQ1sg01m;S6RQ2]O1S6SO2S6TO2S6UO2g01m[S6V!s`-6Ug01n>S6W!#fk,!sD'O2S6XQ2D!sV0O2S6Y!#E>$!sC3!tU-Q1~O2S6ZO2S6[O2S6\!tM$niS6]Q6XQ6Y!s+$\g01oRS6^!s4$XQ3Ip-0Q6X!#o|$208S6!#Q3$!|Z$2Hf!#y_$3!s4%!{I$20]S6`Q2Df1f0O2O1i2K1y!sM$K!sS%S6a!z$7Q3I!y~0O2Q6UQ6[g021;S6bQ!#Hi-!#Ho%`!tR0!s18!sJ$!yE$I!tn%1aS6c!t|+2DS6dQ1`!t|&4O2i2L1m!sc$Li2M1n!s1$MS6eQ1aQ1a!tu&1aO2S6fQ6TQ6ZQ!tl84B!tlE!sJ$!tl+Q!tg'Q6dQ4B!tb,!t]%!tX'g!x?$s!tX'sO2S6hQ6SQ1~g022hS6ig023MS6j!t\,6RQ6R!tT:6j!tN'Rf0O!#[8&3S6kQ2]Q1~!t8'!yZ$lO<S6mOBOBS6nO<O6!$$n;!z,%o!$$f+6Z!$$f'6[!#9y2p!$$[/6Z!$$[36!$;i0!sh0!sF$!#<\9!#Z['6s!#;p/R!|`%t!#<n5T!#<n9u!#<n+!#<;+v!s|0S!s|%w!#<n5U!sY+x!t#3y!#<n_!$8Z;4nO7S6z!$9+i!$&k-7!$:;,!#kkDS6{!yW$ZQ3NQ1O!#SZ$2S6|O2S6}!s>$!$6e%!#4b$1F!t0$S6~!$QC$!#=$/70!#7X'VO1f~!#=-Zi2N!$%]%!sa%Ni2O!s7%2!#w@$OO4O3O6!$%t$!#z]:M!$%_%6LQ!#Qd$KQ!#Q_ML!#Q_1L!#Q_1L!#Q_2S71!#Qb6!#vS&!sS/Q50Q51O4S7!#?U%73Q1|O2O1Q2]!#|S76LQ72Q5Z!#|L0!#?73[!#?70]Q6<f2!#?s0ZO2!s1'\O2!#?{5]!sj1_Q6;Q!#?v-!$Xh%p!#:i&!s0'fG!#?v%!sB,!#?v'!vq+!#?v]6PQ6Qf0!sr&!#>Pa!u6-!#<y,6R!#Tw$74O2S75O2S76O2Q6V!sV-76Q!#>A-!s?+O2S7!$#&$!sQ-O2S78!#>A$!sC3!#>A/sO2S79O2S7:O2S7;O2Q6]Q77Q78!s+$;Q6^!s/$7!#>7%77O2O3Q!#>2<6!wj8!#8}&!u',Q76Q7:Q!#=[^!#<n'6fQ75Q79!#<c_!#<2'6hQ74!s/$iQ!#;uKk!z[$sQ6hO<S7<OBOBS7=!#;R:!z-4!#;d$!wP%>!#;d+79!#;d'7:!#8o17?!#;d/79!#;d37@!#;d/!sh0!sF$AQ6vQ!#9_&!#cw'!#cz2!vd&YQ2zQ4ZQ4[!s5$!xo%`O2S7B!s:'`!sC1[O2Q4aO3S7CO3S7DO3Q!#nR0S7E!#:r'!#nP43O2S7Ff6!s;0!{@$Gf6!#nB,7H!#nS$!sg%ef2!sQ&!|U$IO4O4S7J!#Qg`W!s+-<Q3}O3S7K!s-&L!#iZ,!#]u%2S7M!#R;&7N!#jxB!#nQE!#oPKAO2S7O!tJ+P!#lDZ>Q!#kI/!#m&zbO2S7Q!t}+R!#m&:9O6S7SO7S7T!#p<p:O6S7!$D|G7OQ7MO3!u3$!$D^'7VO7S7W!tbZ!#oj<;O6S7XO7S7Y!#C/i!$E`'7S7Z!#p^+O8S7[!$/vGF!s+$G!s+$Hi2P4__x5!s4$Pi2Q4__x6!s4$Q!s+$@!s+$I!s+$Ji2R4__p!#q1$R!#3nA1O!$@\+!$&>'7\!s3/]f!s,$^!#Z[%!~q$_!s3&!~S$`!#pq+3O2S7af9!#q,-8O2S7bf;O2S7cQ1Zf=!tD%f8f6!$H9%!#<%%bf?!s_/7O2S7dQ2Df7Q3d!#J&2!s+;S7e!#F'-!#qj9P!s+$Q!#qv4!s+$R!#q|%i!#qm+V!#qm%S7f!tm$P!s;&!#p]&S7g!#r02VO1!#EJ'!$+?$3PBL!sa,f;ftfvfyfzp+01H!#Aq$A!#@{X!s+$N!s+$!#G[O73Q1q!#Eh$a!#Eh>^!#EhA_!#D|0aQ6:!#D|-!$qG0!s/+fC!#Dz&!s@'!#Dy+!sI'!#Dx'S7h!#D{\!$ri&!#Dz/S7i!w$MQ2I!tu,!#Cy$jQ6V!s:/!#D`&!yM$!sR2kO2S7l!sE7:O2S7mO2S7nQ6]Q1iQ7k!s+$mQ6^Q1iQ1i!#D<%1i!#D<E!w&3!#D:&!ux'!#D9&!#Ae$S7o!vsH7>Q7?Q7@Q!#@T9!#3a5!#?T9!#?J,7Gf4!$-j2!sP%!s:%f2Q!#?8&p!#?8k7Q!#?0%q!s-$Q3:Q!#>},r!#>}e!#9087RQ4qO7S7s!#:^ZkQ!#='$t!#?M\!vDG<Q7MO3S7u!#<k1v!#@0[4pQ7UO7S7w!sg+!#;\-S7x!#;ZT!#;R$!#;J:!#;9G4!#;+-y!s3,!#;6$zQ7_!#:&+!}z${!#:j$|Q1ZQ7{f!}o$}Q1ZQ4t!#:q%4f5!$\+&7~!#:t%df=O2S80!s\%Q2Df6!#:mGS81!#:g^!#:a$7fQ!#:7-!#9r'!#:A+!#:8-!#6r&;ft!#:51?!#66-!#63L!s+$!#:5X2B!#:5E`!#:5Aa!#:50cQ69!#X3/!%#q%p!#Wo&!s0'f?!#q'&!sB,!#q''!#[6&!#X3e!#cs'!#o]_!tr+!#X32[O1S82O2S83O2S84!#X3$!sV,84!#X3/!s?+O2S85!#A2+!sQ%O2S86!{:%!sC3!#X3/aO2S87O2S88O2S89!#X3$85Q86!s+$9Q6^!s/$5!#:u%85!#:uD!wj6!#nm&!u',Q84Q88!#X3k83Q87!#X3k82!s}$!#X3P[!tY%O<S8:OBOBS8;!#X3Q!wP%<!#X3+87!#X3'88!#X318=!#X3/87!#X338>!#X3/!sh0!sF$?!#>]-!u\$!#jlT!$|S,C!#iOC8!#j3$PQ!#i:,!%lq$S8A!#6?-S8B!}$+VO1fz!#i,Z!s+$!#H:Yz!#5'$[!#5'>b!#5'Ac!#5'0gQ68!#4/R!#;`,!we2!#B_%d!$JV/8C!#ohZ!#WBK!&/R%2S8D!#?X&8E!#T_:4O6O7S8!$-G'!$GfF!#@l'8DO3S8G!#TP&!#?`L@S8H!vW,!z,$f!y}$IQ1Of1Q1]f1!s7%JO2!#=Q9@S8K!$]E%!#iV&!#PP'8L!s;,!#<z+wO4S8M!zhYQ1O!#ls&`O2S8N!s4'fO2S8O!yr6g!yr1nQ67Q41Q2;Q3JQ2;!$/p,23lS8P!s:$H!#V<+Q1[n010!s#$20000S8Q!sJ%g024JS8R!&3u-!#mG+O2S8S!#Bn,8T!sx<O2Q1[O3O1i2S1b!w`$S!tr&2>!tr/Q8!$<\'Q8Q!s]+!sX%S8U!$/QT!|:3!|/%!|&+!$5`W}!$5`1!$n6;!#Rv%!v4+O3Q!$5F&f!$nG08V!y9N!vL71[!vL+S8WeS8XQ!x#8!#>i%Y!x#/Zg024gS8[!s}$;Q8ZQ2>O3!{Y$!wS'S!|-'!s<0YO2!sZ'T!sZ$!sJ%g025BS8\Q!t6/!#5GU!#J/8!#k/8]O2S8]!s:1\O2S8^!#k%$8_!#j|48`!#RN7!#R&+!#RS%If5!#RS77Ff5Q4eO4O4S8a!#6oB!#Q>D!$=>+!#7[Q8EQ4mO7S8b!sgC!#R&[!#8fE!#jv+8c!#RW$8d!#8>I}Q3:Q!#80,!$W5H!#88,!#Pr4!#Pl/S8e!yf=s!#dI%!{s$fQ1ZQ7af7O2S8g!#PF%9O2S8h!s3&;O2S8i!{n/1]f5f6O2S8j!#cxE!#P$B!#Oz/S8k!#O}$!#I4'T!#c]&8lQ8L!#cH2T!$VR%!#:55rftfw!$iV$JO=S8m!#40-!#4,LO4O6!#4172;!s7$Z!#9O=n!#4S'eQ8RQ!&0#08oQ!#41+oQ3JO3S8pQ2K!#Fi&qQ2KQ8p!s5'rg025b!sk3s!$AEr!}aD6F!#FpDtQ2HQ6IQ8f!#F^0u!#cp,ftO2S8v!w\[S8w!w_2!wW&o!wW>xQ!wZ0!sd+!#?[%m!$F^%!$GD5n!#?]0oQ66!#SZTHQ6KQ!ui[!ub-N!tt;oO4eS8y!tw-uQ65!#V$%8!$2s$!%PQ$!%1=$5rO2S8zf0O2S8{!#\g%8S!%8V$2b!$qX'D!#:lk!#:o47BQ!#:K'S8|!#;63!$#'&8^!#;-&!$Sm%2O3S8}!#;,3!$nY+!#;+9!#~^23!#fB%!#f?lM!#f?$8~!#f?+!#8z&!#f<{!#:OF!#gl'90!#}fG!#|LCg026BS91!t`VhQ3:Q!#Ma'!v{G8DQ7O!#|`%<!#z]+92!#h<\7U!u{-!u=X!%=@0!|^$93O3S94!#O9+8D!#i#$95!wF+6!s}G95Q3A!ug&!t6'4gO3S97!uu+!#}Q-!#hp~!#hp92!#H#,98!#hp,3O2!#hm%4tf8O2S99!#h:%:O2S9:!#46'f4Q3`O2!#he$!s7$5f7O2S9;f4!#|f&4vf=O2!sY,6!w/$Q1]f7!t&%<!sc'Q9<!#`n$9=!sO%!$p1$!#}/H!#@;E!#i=;!#@+<!#|A,!#@--p,1Sf9fr!#@2&B!#@7$!#i=%i2T9__sat594!#eO$Ti2U!s9+!#[^$Ui2V!s9+!%2`$Vi2W!s9+!%U0$Wi2X!s9+!y-%Xi2Y!s9+!y;%Yi2Z!s9+!%Hs$Zi2[!s9+!%Hu$[Q1]Q8YQ1[O2g026fS9>Q8YO1O6!wd+Q6M!we'Q8O!sQ$!wd+8O!#9Q$!sL%!wb'!#:e3u!#<[0xQ64f7!#]WI3{!#]W$!%C/=!#]\%w!#]\Ax!tT1zQ63!#]\l!#]GD!#\'V8G!#9p$9?!#\'U!t{,!#[v+Q8J!~3,!#[z<Q!#[F^!#[;+y!x|8z!wN1}Q62!#[87Q8PQ!#Zj&!#Ud%!#ZP/9@!s3/A!#DU;!#Y~1!#ZX+8UQ!#Vf'!#VQ/9!&kL,S9C!#IN+9C!#VY39@!#VY69B!#VY'9A!#VY,Q8\Q!t+/!#Bfk!#Ub,!#Ty~!#Ty+!#TZf!#SfP!{k-!#Sfr!#Sc>8fQ8gQ8hQ!#S;2Q8j!y=/D!#SBrQ!#RAy9C!#Mh<9E!#RA-oQ!#NS38xQ!sJ0!#N12|!#N1<}!#N131Q!#LJ-!$v^+Q41Q1:p,2raQ1:Q!%>|$1YQ4Jg027GS9FQ19f0O2S9GQ4]!#l:'1S9HO2O1Q1YQ9GO!#sQ$12SS9Ig028!&n5$p,4HretO2S9J!%?v%J!&w23O3S9KO2p+01EO6!tP/!u_'~O2S9LQ!t?-LO1!$W\460O4eg029;S9M!u_%O2O6!s$Ag029\S9N!so/!$zB%QQ6?O3O4S9OeQ9Og02:cS9PQ4{!tG,MQ72!$[6$4{Q60!$z}1Q!${7+!${u'!$|K'u!sS4!$~Z'!%#g'!%$G'!%$r'!%%E'!%%p'!%&C'T!u/,!$|''O3O3S9Q!%/m+!s$3S9Rf0O4Q!ux+MQ72Q9RO4S9SeQ9SQ47!wZ'!x/$L!x/'V!x&&TO2S9UQ!&|g,2op+01HQ1!&WA%!se%!sJ$!$_o+L!$_oNM!$_o1M!$_o1MO!$_o29VO!$_o5MO!$_o=9WQ5OO2!u9&O2S9XeQ9Xeg02<1S9YQ9W!u/&Yg02=9S9Z!#oa$=YS9[O2S9\g02>aS9]!~Z$[Q1VQ5OO4Q2yQ9\O1O3S9^O3S9_eQ9_!vw$ZQ1\Q2Dp!%nq6!s%~!s%H3EO1!s$?S9`!sGA!s$ES9aO1S9bO2S9cO2S9d!v1$!$A>3!sH%eO2S9f!sH'!$_a,N!#8e$gQ!$_D'N!s[+hO2S9i!s[0!xz%!s[&j!#d^+NO!%y?%9kO2S9l!s[1A!s[-mQ!$wq'NO!%Pt'!'2g$9nO2S9!yV$p!y^&qO2S9rO2S9sO2!xf$\Q9c!#?wA!$p0'!$o2'9tQ!$nx-!$2<'!$nx&!$'w19!$ov,!$pA&S9!$ov0T!uF%!$ov6V!sY+!$ov29!$+0&4=Q4>f0Q!%v6$!|o%3!#<7X!v'B9tQ9uQ9vQ9y!#J=0!$,WTk!#J:L!%f{&9b!%K<+9z!%b\I9{!tr&3p!$-7$9b!#I|5@S9|!%r{/!v`\O4Q47Q9fQ9s!yy$iQ9e!vtS!x@+1!&Qn,+01I!xE~!xE3!#d-M!#c[%_O2S9}!#cr&]Q7CO3S9~!#wl4:0!y?+!$JSD!$Ief!#HfD!$I#[7UQ!$HDF!$]L,9zO8S:1!$H$':2!#^6sB!$\DE!$Gc$7|Q7}Q1Zf<Q!$G3,>O2!$G&$9bO2S:!#O0%S:4!#I_:S:5!#IhK!$ZoMW!#v8&:!%LL%!s;&!$1E':7!$G^2W!#]Q'W!$G^8<fufz!%N0%!~G%@!|bY!~G&iQ9r!s/$gQ9h!~G\:7!u6,fz!~E~!~E9!y66!}[/!$mBC!$lAf!$kaD!$%A[7SQ7V!}[Fw!}[0!}X,!#hh~!#hh37^!}O$`!}B&!$e~$f!#>V$]f7!$Qt+:9O2Q80Q:3!#T4@S::!}S_!}M+:6!#gD2WO!$dl=W!|{&w!|{0?!{@Y!|{&lQ9q!s/$jQ9k!|{]6!u6,f{!#Aa~!#Aag!%x/-G!#A+I:;!t=&4AQ3R!#@}5:<!%w81WO1O2S:=!v9g!wt&pQ2o!s/$mQ9o!#A:\O!#IY%WO!%w|$!s5,p!&7+R!ts/!#Fi~!#Fi0!#wc9UQ!%gL0!#G,Kn!#G,'!x|K>!u3&1Zf1Q6|!#=u$1!sp$!y27?!y2,A!y2-@!w@jO4Q1WO4!s$'!#OF-g02?AS:A!#WD%M!#WDNN!#WD1N!#WD1N!#WD3:B!#WD6NO!#WD=:CQ5NO2S:D!$TQ$:D!#K]$2!#Q\/:AQ:CQ5VO2S:E!sO&E!sO>WO2S:F!sO&F!sO>XO2S:G!sO&GQ3F!sO;YO2S:H!sO&!yJ&2Q2oO!'-w'S:IeQ:Ieg02@ES:JQ:CQ4YQ9Z!$XL$O2S:KQ9]!$XZ%5NQ9bO4S:LQ4YQ!s@0V!s@&M!s@4W!s@&N!s@4XQ3FO4S:O!s@4YQ9nO4S:PQ2yQ:KO1S:!#^v,S:RO2S:SeQ:SQ1WQ2oeQ2oeS:Tg02ANS:U!yP&N!yPOO!yP2O!yP2O!yP5!#]n7O!yP@WQ:QO2S:XeQ:XQ47g02BWS:Y!#a$%Q!u0&O!u0OP!u02P!u02P!u05Z!u07P!u0@[Q9]g02C_S:\Q2;Q5sQ2>O4S:]O4S:^Q1ZQ!u=-!sU$Q!sP&t!sP&_O4S:`!sP?q!%ga%!#_f/GO1S:a!#]<%:bO3S:cQ3JO4S:dO4S:e!sxB!%dq$!#nq%3S:f!sc&gO4S:h!scE!#j=&aO3S:i!sc&jO4S:k!uBEz!uB'@Q1x!u:'lO3S:m!sp&!{P$o!spE|Q5rO3S:p!s^&qO4S:r!#]m$:sO2S:tO2S:uO2S:vO2S:w!#]w%!#7k$bO2S:xQ1OQ8zQ3dO2S:y!#^5J!%Mf':z!#>n/U!#8b${!#^G5WO!#^G7:|!#^G+!#]l':}!s|0V!s|%~!#^G5X!sY';0!t#2;1!#=8b!&Y2NQ!$4&+!#<lH;2!#\p&!&XW/!$+j$!#<m5;3!#`Z/OO3S;4!#<XX!xS63cQ3eQ3fQ!&VU2f!x+2S;5Q:=!xM6Y!xM9;6!xM,!wr,7!xM0X!xM$;8!xM6Z!sY+9!t#3:!#bJ~!#bJ,!$:P%!%8#&S;;!xPK<!#bB+1O!xM%5r!&VG%S;=!xS7>!#bM/QO3S;!#M2Y!s+$!$ib'!#>H+!%S6$:[!%QN$;@!&%c'OQ1]Q;@!tq/AO2eg02DeS;B!sY$sO2eQ2;p-0g02EjS;C!#4@%:]O3S;Dg02FGS;E!#4d,g02GKS;F!sO0GO4Q!sy%;GO2!#|j,101eQ:^eQ47Q:`Q:w!%3,&!$]X3!&8A$;HQ2!%X'+!$<k$!sP3!%qM$;I!&Zd+!$I4'!#5c';HO2S;J!u|'H!sR,S;K!#5kA:zQ:|Q:}Q!#3x,!$,s~!$,s~!$,s^9!$Z[/S;L!$,vtS;M!$,yN[Q!$Z$u;N!$Z$1Y!#bn&;O!tD$P!s;&!#bn';P!#Xq2Y!$Z=/Y!$Z=-wfyf|f!#Cz$O=S;Q!~]YS;R!#85M;5Q;6Q;7Q!#6T,!#lVD7D!#l22;S!$Pr77F!$Pm56!%81&;T!$Ppk8D!$=~$;U!s-&VQ3:Q!&:l+;W!#bpe!#bN]!$MJH4o!%Ln2;XO7S;Y!tGZ8c!%7+$;Z!~$J!$Aj'!$M|&!#;C+[O!$Mm~!$MmB!&O2-;!%Kr,f2O2S;]!#nz%1Zf!&]q$]f3!#dG'O2S;^Q!#dl$<O2S;_!s}&8j!&lM5!#31Z!#dX>!#37'[!#37'`!~w3[!#da5[!~}/@fyp+01@p+01M!#:|$>S;a!#3'X!s+$!#>b,!#;@$[O2S;bQ9>Q;HO1S;cO6!#>}6fO2S;d!sU&eO2S;f!#<,&d!#<,-gO2e!#>'%5t!#>~'Q!#>y+_O3Q!#>q/Q!#>l+_O3S;h!#>l+h!#>l5`!#>l$eQ:v!$1,&!ty%r!#@e&p,1SQ:b!#><'S;i!sM'q!s>$S;j!$E<$g02GhS;k!t\+1YQ1rO1S;l!%:/%JO3S;m!$EH7!#6\K!{=$!%srm3jO7S;n!~<,!%'Z\!$ZV01qO2S;oO3S;p!~a+q!$[AO!v}%r!#3O1!%tfE;sQ!#Ca'3oO2S;t!zE/f1!tl&uO2S;!$/_$]f1!xU/!}l/S;w!&2k$!|B%2S;x!|BeQ47Q;jQ;m!#DPR!xl4!&nyO;oQ3:Q;r!vj&!%#^;;j!%#E1;y!u^Mg02HhS;z!{p,rQ2a!#G1U!{SZ!#T'+;q!#N/J!$1K'\Q;v!#Mu6|Q!#S:~!#S:%!#B'6!u{Z!'%XO;p!}l'sO2S;}O3S;~!}+1!vfI<0!#Qo1Q;u!s{$!'%9:<1Q!#Q]fQ6Wg02J7S<2!&E['2aO2S<!$V$/!uU$<4Q6_!#gD%<2Q6RQ1Og02JQS<5!sc+!sX'!%XW%!#>y'<6!%sL-<7!}u~!}u6!$T4$;}!}uC<4!}u2<8!vvMO4Q1:!#6-&rQ9!#m4%9GQ1]Q1rQ74O2S<9O2O2S<:fWf1g02K3S<;!s[-FQ19f!vO$<O2S<=Q2DQ<<Q<9O2S<>!#my$!s<+!s~%1s!#m^%<?Q6]Q<=Q<>!sJ3!%HG-sO1S<@O2S<AO2Q6`Q<=O1!%J0@<<Q<<!xB&!tg%BQ<9Q<A!%Iv9]!%IvE]!sS&!&7r41]!&7r9<C!uf$r!yt'rO2Q74Q<@Q7<OBO<O6f0O4S<DQ<!&J|K!#^`'<EQ!#^N-!#_L'!#^N&!#^K1<F!#_L+!#_o&S<G!sd'!s>'O2!#_I5[!sV+H!s|3I!#@=,!$f%V!#?nV;pQ!$uWL8DQ3?Q;~!#?<'!#A9`<!tI0S<J!tLG3h!tL+S<K!#M,H!zY'!|x%]f0!#@Z$<Lf1!#|t&1]Q<L!|]+!sQ%!%E<$Q2Df2!#@{$3`!||'M!#Ki4f0!}x&;O2S<Np,1Sf9O3S<O!#3\0P!#3\Li2\3Hx!#4D$\O2i2]2Hx!uI$]!|X%O8!#}R2Q!#b4$!uV%Q!#bG-!#C0,Q1ZQ!#HQ&Q!#HL0<QO1g02KZS<Rg02L:S<SQ:b!%n{%S<T!#Hc%O2O2e!#Jf1:cO4!#K64dO3S<U!#K9;!sE$V!#K9'<V!#K95e!#K9$hQ:u!#c#%!#bg'!#bj-;I!#9k-W!uc-!v9&!sC,X!us3RQ1Yf0O1Q<RQ<S!$bH,!um%Y!um-!wA$!#cS$ZQ!#cK/!t-,Z!tK-!t;5!w0$;HO!$r~/JO3S<[!#LX`!$D]A4!%-q37C!$IP&4!%-n:]Q4a!#zL$!%-^1S<\!#4K'!#\CD!#[Rf!%BH_qO7S<]!#\]C!&&hZ7UQ;XO7S<^!#[}]!sg$_!#6TB;L!#pQA?!#\40<`!%'#0S<a!$Kt~!$Kt;!#[x$!%C<$2O2S<bQ!%&w$9O2S<cQ!&$D,9;!#\4&<d!}w+!sN%ef?O2S<f!~6,!%&V1!}<,g!&$]N<h!#\e^!s+$!$Ll+;`!t_$!#\?&!'0d'!#\nUf{f~p!#\r1AS<i!#9L-!#9IL!s+$!#SV,<XQ<[!#H_~!#H_5!#XI$!#H_DX!#H_2j!u^MQ!#SQ,;!%<['Q!#km|!#kR,!#5c~!#5c+!#j7D!#i8D!#hq,<`!~},k!#h<~!#h<2!#gn';^Q!#gL$9D!#gD?S<l!}`_Q!#f=fQ6WQ!#S=-!%CR&S<!%3E$!#>}&!#4:+n!#SG4Q!#SB5<6!s96O<S<o!#S<~!#S<:!}[Fn!}[3p!vpMO4S<q!#S?+;I!#S?1;IQ6R!&t>,<r!#HN$fSf1Q!#SA+!$#i3!&]F$<s!#Qf%t!#Rm+<sQ<rO2S<uO2S<v!#C#%!sG1!w{-w!#9y$xQ6]Q<tQ<v!sR3!#R3-!s]&1S<yO2S<z!#Sg%t!#SgH<BQ<uQ<z!#S\_<C!uX$!&cw&<sO2Q<rQ<y!%ufR!zA8{!#Sn+Q<x!zNB<EQ<FQ<GQ!#R5&!~b?!#Er'!%MO4!$h['4`!#E_<|!#{N7!&4k'7!%a>+f2!s2-!%MT/!s1%!&M:$7O2!%as-S<}O4O4S<~!#T1v!#l0+!%qX$5O2S=0O3S=1!#TJS!sr%=1!#|~$=!$Pq'7S=3!#EnC!tsF!t,%0!t,&4!&7@4!t3a!&Nr-t!$S#'!#GwY!#?kE=0!t1'7S!t6\7R!#~-$=5!sgC!#IQD!#XRH7u!xF+!#=K'=6O8S=7!#=P`i2^4__x!sR%^!s+$!#=^K!#YW/f!{'$8!#YV/=!%Mo,S=!#d:$=!#~x%!%LT$!sE-;!s3,f3!#8b$!&Ki%=<Q!&KJ$:!#7d$7bf<!s0+>!#ZZ'6f!&&^$f7!t&$f8O!%MW?S=!,35&=>!#?DQ^!#?J4!$3y1\O!$#h%=?!#J5+\!$3y,=@!$oi2\!#JB'\!#JB/<N!#J;+9fA!&8J$@p+01A!#;@$@S=A!#=#-!#<|L!s+$\!#X-%!#\O0;bQ!$#~'ZQ!$#`/!wy,B!#XBEeO1Q!#YC/!#\23f!#\26gO3S=C!#\2;!sE$D!#\2'=D!#\25h!#\2$kQ:t!$$E/<ZO2Q;K!#[n+!#CA&aO2S=E!#^c8Z!#ZY4=F!#ZY~Q!#Yb~!#YbY!#YCf!#X|D!#62D!#86E!%Gj'S=GQ;[!#X]0!#XZ~!#XZA<bQ!#XF$<dQ!#Wx-<g!#Wx$9=!#WhM!#M'^!s+$RQ!#VTj=EQ=F!#Kw~!#Kw;A!#KwB=E!#Kw1=H!u^MS=I!#VW-<Z!#Oh+!$K:~!$K:~!$K:q=G!|eh!%Q][[Q!%QHu!$ILZ!#\Z~!#\Z~!#\Z~!sH$!#K0D9?!#Jz'!$/v,!#7Wy!#7NC!#]4-1]Q9D!#A-+!$E_{!#]>h!#YV-<W!#YV1<WQ!#YI8<w!#Y1$=J!#X<,w!#Y1$=KO2S=L!#Ag$!sG2!v4+!#IS$MQ6]Q=JQ=L!sO3<yO2S=N!#Xq$=J!#XqK=KQ=N!#XqcwQ<w!#Xq&w!#Xq'!#X-/=M!#X-q!#WJ,!#VEx=2!#V+Z2Q!+5|,!#Re,!#P\b!s+$!#PTZ=9!#PK09!ys1Q!#NefQ!#MAu1!$&j,=BO2Q;g!|9&!#Jj8=B!$#[+a!uZ-1!#M;>i!#M;6j!$NW=jO3S=O!#M8+O!#M85k!#M8$oQ:s!$NW0{O!$NW/l!$NW+=!+O%'z!s>$S=Q!u[81{O1S=R!&SV%JO3S=S!$NR~!$NR:!$N3EZ!#`;J!$ME$!uk$T!$MET=UQ2HQ!$M:$3^!v}%f1!v{/!{E/S=VQ!$Lpj=QQ=S!#Hj~!#Hj5XQ3:Q=T!#HjCQ!#Hj2W!u^M!#Hg-!&gV%!uZR3[Q3_!$K9~!$K9;Q3nQ3q!$Hdj!#tH/[O2S=XQ=E!#t-L!&cS+=YQ=I!$Er/{!$Er2{Q8!~h$Z!~o%[fW!#qR/{!#?/%\!#>=%=ZO2S=]!#5i%\!#>S+!,`x$!#>w%^Q6]Q=\Q=]!sJ3!#=c-aO1S=_O2S=`!#?/%\!#?/LZQ=`!#?/b1{Q1{!$E#&{O2Q82Q=_Q8:!$E#,=aQ=^!#?2R!t['!$CI~!$CI'3Y!#>wTl!#>l4!$B'W3~!#=|/3~!xs+Q!$AZ6Q!$AC1=b!|3R!#=JD!$A6%zO2S=c!$A6/l!$A6/!#;09=c!#=e':l!&gm%S=d!#=c>m!#=c6nO3S=e!#=f;!sE$f!#=f+f!#=f5o!#=f$r!%HO%!uX,}O2S=gQ:yO2S=h!s?'|!&=M$=i!#=X8}O1S=j!'R-%JO3S=k!#=X~!#=X]!#aED!$de2|O2S=lO3S=!$;:'=nQ;;!#=^FoQ!#=^'1!$cr,!sy$pO2S=qQ;=!#=d2r!#=dliQ=k!#=d~!#=d4=lQ3:Q9!+YMBQ=i!#=d2s!u^M!#=d/!'pA$!#_HS!yxY!$cQ,=n!$_iI=t!t=&3\Q=q!#4f3@S=u!$cQ~!$cQ~!$cQF=m!|X'~O2S=vO3S=wQ!$cQU=!u$'!$cQ'=p!s{$!$cQ:=y!#Akw]O2S=!%@y$!#rm&!uP${!#A{L]Q1~Q6lO<S=|!#j$~!#j$:=v!}VD{!}V3}!v\M!#DC/}!#DC2}Q6SO2S=~O2O2S>0!#DC1}!#DC$>1!#DC&~O2S>!#<G%!s<+!so%1!'hg%S>3Q6]Q>1Q>2!sJ3!#Bw-~O1S>4O2S>5!#DC$>1!#DCL~Q>5!#DCc}Q1}!#DC&}O2Q6SQ>4Q6m!#DC,>6Q>3!#DC~!#DCc=m!#DCS=w!#DCi!$_H$|O2S>7!#DM/>7!x}+!#DMG>!$kHM!s+$!#DMK!tk$9O2Q;A!#D=%!#Am8>9!#D='5r!'m&%S>:!#D=>p!#D=6qO3S>;!#D=;!sE$<!#D='><!#D=5re!%_W/O4O4g02LWS>=!s{/!%[D$!s~$O2S>>Q:]Q4YQ>>Q:_!s/'d!s/'g!s/'j!s/'n!s/'qQ2yQ>>O1S>?O3O3S>@O!%Z`+>AO4S>BeQ>Bg02M`S>Cp,2fxQ1Eg02NlS>DQ2Y!s%~!s%G5vO1S>!&68A!s$YS>FQ4YQ!&Mg$!s/k2yQ2;!%[&&!w,%G!s1,HQ4YQ1;Q9[O1Q3vQ9[Q5ZO2S>I!s?6^!$``$!s<2`!s<8b!s<12U!s-&y!s9'O1S>J!td/KQ9^Q:RQ>!%]5$!u8$!%]|CQ!%]|1Q!%]|1QO!%]|2>L!s,%M!sN&!$pR'!+=$&!sV,S>N!%^$$Q26!+`T%RQ28g02P?S>OQ5~Q4Y!ud$6!#>%$!s4&!s=/[O1S>P!s7-\O1S>Q!s7-]O1S>R!s7-^O1S>S!s7-_O1S>T!s7-`O1S>U!s7-aO1S>V!s7,57O1S>W!s7'!+Ed%!s4&eQ5O!s:$zO1O2S>X!s?'w!s/'`!s/'y!s/'{!s/'l!t3-?!sz,6Q5@!s40A!s40B!s40C!s40D!s40E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40!&E/%!zP$3!s$?S>Y!sGAO!%dk$g02QHS>Zg02RNS>[!+M1,!+Fe&Q4YQ>ZQ!sB&!+KU$!sB6!%bC+2!#Dy%5w!sc3!+L~$eQ5^!si$aO1O2!sk3[!sf,b!sf?k!sa$2yQ>Z!$Lq%>\!uO'S>]Q>EQ!%kY2vQ3z!sy%:KQ!%lo'!%l^'!%lM'!%l<':P!sj32!&~c$2Q9a!~s%^!sw+!sJ,!u6&!sB8[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=857!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=%:!&TM=!s$SS>_O3S>`!t:$\Q5s!s/'t!s/&:c!s/'f!s/'i!s/'m!s/'pQ2yQ:!&Qh$>aO3S>b!t,'cO!%rc%!#Cw$:\O2S>dQ!%n6$!t@%5t!#3-%dO1S>eO3Q>c!sX&!s%&[Q2HO2S>fQ6jO2S>gQ9[O2S>hQ9]Q!s4$!s/$fQ6jQ9]!sV%!+Vx$O4!~L'O4!#5F+!s^C1zO4!#y>$!#59'!sYC2BO4!%IE$5`!t4Kq!sY+^!sYK|O4!#dM$5Z!vS&h!w<%i!x@,jO9S>kQ9RQ3IQ9Zg02STS>lQ2{!&['$2S>m!t,$!s9+Q!sU$O4S>nO2Q1RQ>mg02T]S>oQ1EQ>DQ>FQ3JQ>HQ>Kg02U^S>pQ26!#BA$g02VjS>qQ2HQ>MO2Q>AO5Q!&\A&8Q>nO3dQ3Kg02WJS>rQ10f0O1Q10f1O!-Kn$RQ10f2O1f1f0!&sI'9Ff3f2O2!s/%!',[$>s!#NP$!sI,2f1!sI%2f0O2!sc%10f3O1!sA$!&DA&>tQ>s!sB&4O1!t$$!'DB+Whf2!tJ%f0n20!#LE&12!s-%0i2_2b!#Nu$_i2`2b!&no$`!s+$MQ!uJ4>tpB112_!s+$`!s+$Mf0Q19Q27Q1YQ26O1S>u!'\d&6O!+;w&9F!sK%!uI$Q19Q>uO2O3dO4i2a1!$D4$aS>vf4f3!u%&L!+~x+1Zg02XLS>w!%}y%Q!%}yNR!s6+!#F@$!s6-!$Tf%!#F{3xO!%}y+4X!sD/!%}j'>yg02YQS>zQ>kO1S>{!xQ%ZQ2:!#R,%!-T~$2ZUS>|g02[]Q9^g02\eO2S>}Q>{O2O2Q2>O3S>~Q!&b;&!xh%S?0!&bG%S!,$H4!v/%]hS?1!#Q5%SQ>yQ>kO4!,&84Q!#Hb%S!,&8%!,dx%0!&bd%!u>$^lS?2!u>%?3O2O1g02_nS?4Q>y!sb$g02a5S?5!sJ&6O3!st$!-Zg&!yF$!uC$!wy,Q!wt+R!wtOS!wt2S!wt2S!wt4?7!wt-6D!wt8?8Q!wg0!w6+!w,+T!}@&?9!w02Q!w'+TQ?8!w':R!w'&T!v5$S?:!w-4?8Q!vy%Q?4Q?8!sv&!vg9!,/ZIT!tC&V!tC&;!,4[U!,2~$UQ!,2y4U!$^N'UO1Q4IQ!,2o'!s6$!,2]3U!$vr/?<!sY$MQ!,2S'UO!,2S2?!%+_,Q1!,2S$!,62:V!{{%=O!,65G!z>1T!z>OU!z>2U!z>2UO!+vS<6x!z;9>!z;=?=O3S??!z2<VQ?>!z2/?;!yp5>!yp/>!s\&!yp3!v00U!v0OV!v02V!v02V!}H5@!v3-9!v3:AQ>{f1!v35!xa+W!xa%BO3S?C!v?<WQ?A!}K:U!|-&!-MZ$S?D!vY+1!vY'A!vY/!&B:$!vY3!}CJX!t;&Z!t;&E!}C\Y!}C6Y!}C+Y!}C2Y!}C8Y!}C1F!}C3Y!}C5F!}CMZ!w`%GO3S?H!}FF!z6+W!z6OX!z62X!z62X!}@>;0!z39IQ>{f3!z351Sf6!uK%JQ?G!#<\3!z,,Z!u@&X!u@OY!u@2Y!u@2Y!|P5K!uC-!#_b'!%Qf'?L!uU9M!#31/!,{}+4!{V'M!{V/M!uG%!{V3!v957!v9%N!xm&!'ZV$?O!vE>[!vE&Y!vEOZ!vE2Z!vE2Z!vE5P!xb/9!v39Q!~}:Y!}h&!-Sb$S?R!vM+5!vM'Q!vM/Q!sS%!vM0!~{J\!t9&^!t9&S!~{\]!~{6]!~{+]!~{2]!~{8]!~{1T!~{3]!~{5T!~{M^!y4%U!#=@G!z#2!%_%$?V!sq&!+G<$?W!z#>^!z#&\!z#O]!z#2]!z#2]O!,5OE]!}C+!#J?8?Y!}C0S!yt+8!yt'Y!yt/Y!uD%!yt1!u`/_!u`&]!u`O^!u`2^!u`2^!|a5!&Ke7^!uc+[!uc9\!|s:]!{`&!-X?$S?]!u}+9!u}'\!u}/\!sS%!u}-!|qJ`!t7&b!t7&^!|q\a!|q6a!|q+a!|q2a!|q8a!|q1_!|q3a!|q5_!|qMbf!,V?J!yT+a!yT&_!yTO`!yT2`!yT2`!|6G`!#s73!yN/`!|30^!y4+<Q!'5;-`!u+Oa!u+2a!u+2a!{Z5a!u/7a!u/@b!zt/b!w\$!zt1!z_3a!z_&!-\:$S?c!ub+=Q1Y!#Xe%!xN%aQ9KO2O!#T6$b8S?dQ!s%1!sn%;lg02c:S?eQ2a!z:,b!z:/!#\%$!,tS$!%BJ3b!z\%f!%^i%Q?e!#mZ'!uy%!sG$O3Q;lQ!t37a!t-0?f!$_%-!ss/!vq+b!#3M'g!s_$=R!sM$!{T$2S?hO3Q=j!s9$]!s9&i!vp+S?j!$2W+!yE%!va2!yE+a!yEOb!yE2b!yE2b!yE5k!yE-?g!y69lQ5~!y6+l!ww%>]!y6>b!y6&d!y6&m!uS+>!y63b!y6+S?nQ!y48d!wz6c!y/3S?o!y2<c!y2%p!wN&q!y57!sJ&r!y88c!y8+S?s!y;,p!y;/S?t!y>8c!y>+uO2S?v!yA&!y6'!y',!#5Y$ef0O1Q?jQ4S!wY$q!x+$!w#3c!w#&e!w#&w!w#+?!w#3c!w#$S?x!ts%y!w&9e!ul6d!#8G0z!w,%{!%hp&!va4d!sN%|!va8d!va-}!}~>!sk&!,{k-1S@0!vy8d!vy'@1O2S@2!vy>012Df0Q?pQ9>Q?pO1O6!}0'!z[/!zA6!ym$?pO1Q!y3+sO3Q?tQ!x:>Q4SQ1:Q?yQ1:!x+5d!x+&f!x+%@3!tP+@f0!wf9f!vq6e!{j4@4!vv'!vs1e!vs$@5!w|7!sB&6!w|8e!#5q4@5!#5qCe!w^+7O!w[BSf0Q?xg02d7S@8Q?xO1S@9!wc,!{?/?x!v:4{!wc$~O1Q!z5+}O3Q@0Q!x|?!{|$!#B%I!wC$!uK%;S@:g02e=S@;!sbI,3HLbp+01g!x2%!vv+f!|i0@<f0O>!t`K!y$&g!wu,@<!xl%=g02fIS@>!t<%!s=$;!$DMA!&#k'l!#>a&1!%~|,lO!%~|/!&#w'nO!&#w6!&#t+m!ss7m!uc%?!&#t5o!yH+@!sy2!$Q6/!$F77!+EX,7FO4S@A!$FGC!$E[>!&Oc$!'x'+@B!%,hB!%rK<!+Ee95O6O7S@C!$\qdg02geS@DQ!&N8%<O3S@E!$H;G@EQ3?!u^,O7O8S@F!$}@S@!wb0;]Q!$Fa&f2O2f4O2S@G!s:+Q<SQ1]f2f3O2S@!,nT$@I!$OY$@I!'tP$!xf%S@!,NY+!$}-6@!+G;,2!,t'-!%o%,20O!%o%,Up+01TO6!$IP-!$IML!u92!#6_2g!{A%K!s>+O2S@L!uO&L!tk'O2g02hHS@M!#3EM!~M&i!#7D5h!#3L0N!~d%OQ!~_%hQ@NO2S@P!t~6h!sX%QQ<SQ@Q!u+0R!}I&hO1f1!#3CJ!~N+!~</!#34'o!#34An!#346nO!&4#7!xC$!ss6!$R9J!$Q6?GQ!-=Z+<Q@E!-=JI!{{%S@S!tN&!#~f$1]f0f!vq$T!$QA$<SQ@Tf0O2S@UO!-=R'!{A%S@Vf!,9z%21!zu-O!+VrYf0OB!#9GMQ@OQ1YQ@Q!#>`6!yC$O3S@Wg02iOS@XQ@P!#VQ'Q@PO1Q@RQ4I!sV-1O4O2O;Q!#;pO!#@}+j!{T6i!{T1Y!tb%Z!#A$8i!sK%[!uF7i!uF'\Q@X!|;&iQ@YO2S@]!uN-]O1!wz$!+=y-!u\,i!u\'S@^!ts2aO2S@_!#=jQQ@\!#=h,_O2O3Q@>Q@^!s3%!#=^K!#<9+`!|^0o!#=a8!z+$!|^5S@a!}V+!}%+S@b!sy/20!w'%c!}\62!s|:d!#=gE!#=WD!#=&D!#<KfQ!#<F$9?!#<F%e!#<FHe!#<F3!#<Cd!#<23Q@!&7N,!#<6$f!#9e%f!#<6-!#<3L3!%a>,@g!#<6/3!#<6-Xp+01W!#<6k!}p4j!yk%h!#ay-!#:=,i!u\&i!#<C+Q!#<>R!#3n+l!#3n5k!#3n0j!#32$k!#3n8k!sK%l!#3n6k!#3n&m!t4;aO2S@n!sK%o!~L$!#4>&kQ@jO2S@p!#4>,p!#4>%l!v/0q!#4A+k!#4A+rQ@nO2S@s!yB$l!uG/t!sk$t!sk0u!#HY+k!~K+v!#>>K!#3$,wQ!~n/!#3l'!~n;x!#3l+!#47&S@y!#3l/1O!#>G83!sy:z!#>Jg9?!#>J0e!#>JOQ!#>G0Q@!#s{,S@{!#>N+{!#>N$|!#>N2!#>K'4!#>K/S@}!}-Y!#>NSoQ1YQ@t!{>1@v!#:5$XQ@s!zW-sO1Q@uQ4IQ@v!#>8&g02joS@~!}PW!}S&!|E7l!}S0A0!#W?,!}P2l!sH%1!}P7l!}P&A2!t1;aO2SA3!t+-A!tF04!#XH9!#SK&SA5!t/%6!~1%!~7,lQA0O2SA7!v^,A7!~7%A1!#?O7l!~4+A8QA3O2SA9!sc-9!sc&4!sc2A5!s\':!,uZ$!#?sOA6!#Y3&g02l:SA;QA:Q2I!}M$EO2SA<!xT&mUSA=!xTZ!xW&n!wL6m!xW1>!xW=!#VU$A?!xW7m!xW'@!t1;!xW$A!xW/?!tF/B!xW:!#L_&SACO!#\X,SADQA;!xb3mQA>O2SAE!w}-E!w}&?!xb8m!xb,FQAAO2SAG!sc-G!sc&B!xb3C!s\%QA<O2SAH!xgWD!#^l&g02nbSAIQ!sn$!x\%30?SAJ!#zbFo!#cj$21Q2!-KK'AK!#zbU20!#zb4!#U0$P!s0'!#zb,!s6%!#zb2!sV%!xD,L!#zb120!#zb3A!-ND5!#zb921!#zb4SAMO!#ze3fIQAJ!vR>n!vR&!/|H%AN!#d''J!/|a-!#~IXo!#~I5o!|S+o!#~I1o!#~I7o!ve1O!#~I2o!ve5O!veEG!ve&!#S4$AP!#~L:!#3@1!#3C%o!~86n!tv1Q!#3C<n!sH%R!#3C6n!#3C&S!t1;aO2SAT!#3C-R!tF/U!#3C9!#X>&SAVO!#hu5SAWQ47!y55m!#mM%!/Mp$SAX!y5+I!+<[$AW!y6UQAW!y7&n!y76n!vG/!y70n!y7+SAYO4SAZQAQ!x~3n!x~-SA[O4SA\!vE$Q!vE/]!y/'SA^O;SA_!y501SfKf!yT$S!us$!y;%`!|}3aO2!#q'%!sN%m!#uM$Ab!#q8+!|^/!#pv920!xY,AO!yM=o!u0%c!yM7o!yM'!#zV6oO!#p_3Ac!v',!#BM1@O!#o+<i2b2r!/8[$bf9!+AR$+01hO6Q47QA_QAag030YSAe!xwLAI!#:\5nQAQO2SAf!#9w,f!#9w%R!#Er-Ag!#:_+!xh$SAhO4SAiO2SAjQATO2SAk!sl-k!sl&U!sl0lQ4IQAVO1SAmO4SAn!#:n%Q1[O2QA^f0g031_SAo!tl&nQA\QATQA]QA<!yb%Q1[g032hSApQ2Hg033ESAq!{G:AgQ!tw%rQAlO3!sF&!{7$O3QAmQA[Q!sn$!s=$!%B5%!sL'rO2!sW+O2QAlQAQQApg034SSAs!#J}$!sa1!#Ko%At!s_%O1!s-+ArQAZQ3IQ!s_'At!t</O1O2!tX&!sG'!uB5O3SAu!}{=O3SAvQAhQAY!uK-!st%!tg'w!se3O2SAxQAxQAg!~m-!$c`$Aw!tq&AxO2!#P>J!#Nz&SA!#OR0!#8v$!#PM45!#OR8Az!#PM+4!sy+{!sy04O!#PM86!sy:|!#PMg@EQ3|!%:V-!#PBQ@U!$iO%!#Ox47O!#Ox/A!#OxYSA~O8g035bSB0!x7$YQAhg036>!}z/O4O8O!,>-BAyQAzQA{Q!v\keQ3|Q;U!v\\|Q;\!v]1Q!vF[O8Q!v>&[QAmg037O!#;I,!v6S3MQ!/>@+27!'tk$\!#lTZO2O4O8Q1RQAq!#5^$O3e!wrX!%NX=!%N6D3<!'I&%|Q7L!wzHQ!#p4/!'C>$7]!wx'!{Q/!,Q_[!t,%ATQA]O3e!%G/&[O2SB1!sC'<Q1[O3eQ!s8+!#?o$3eO=O>!#?l$fCf1g038]SB2f!$;T$:Q9T!s/&!+Vw+tO!+Vw%B3!sB3:a!sB+4!s^4H!sB+5!sB42Q1b!#Ax$!sG$6!sG4c!sB+7!sB02B!s=$!xE$:O1SB8!$Ej+O3O3Q2=Q3Kf0O5O2i2c2Hr!w]$c!s+$0!%Bu&i2d3HBR!vn$di2e4HBR!wT%e!s:%!s+$a!s8Ai2f3Hm!%Yh$!/HT$fi2g4__rc!s4$g!tB$fi2h4Hinv!s4$h!'/b$n211100001012!s/$0!$A'$ai2i3Hf!u'%i!sSEj2H!0I#$j!sRC!s+$2!sL'0!sL-123000i2k1!uO%ki2l4Hsok!s4$li2m3Hf!%g,$mi2n3Hv!s3%ni2o5Hpin!uy%oi2p4Hsc!%RP$pi2q3Hs!v$%qi2r3HR'!s3$r!-u{,4y!#k4%ri2s2C!$z6$sf0O1Q2TQ4FO1g039hQ1s!$C,%I!#;9$CQ1O!s;2g03:OSB9!s=2!sT5!/0e$!sO/!0@E%!$Q76!-ySQ!uQ&MO1O;Q!-y/8!#nW%!tJ'KO1!+`\$!'TC$!-~$&LO!-~$3!#L:%M!#@P/M!#A7'M!#L4$!#7f$M!#:~$!#Hk+M!#PE-Q4M!sN,!'?n$<!-id&!s8'O5SB:!-}/LO!#O#%Q!#Xb+!v]$!-|V9Q!$R9H!s-$EQ!-|I-!u]$Tf0QB:g03:k!v1%!#8f@6sQ6u!,YCe!$5r?!&F[$!-Zy'B;!#wL'B!'oFCQ2!xl%sf0!$+Y%sf1O!%_t/!-Cm/:!#<DZ!vGS!&2c54!&f{08]Q4\!s>$^!&f{8!$:'+!-{xC!,O[94hO6SB<!#{^B!&AZD!-yh[4pQ4m!%Yj,B<!&@u_!&6i&!v{6r!,Q?'Q4sQ4uQ99!#=V$f4Q2B!,Q^,!s+>!#{V6!&6k$!&6Y%!,o6'!-&D4p,!-uN'VO1f=ft!&]V$LO:!z0-T!s+$U!s+$!,S#$!&+t$X!s+$Y!s+$Z!s+$[O3SB=!-uL'B:!#5+-zQ!+m3-OQ:CO3SB>Q!-pZ+!+kk'!-oB,3J!-oB&\O4SB?!s@,2>g03<9SB@!-oa%1sO1SBAO4SBBQ!+m%2!+m;'!+mM'!+m_'!+mq'!+n''pQ5sQ:fO2SBC!s:'x!tH3kg03=]SBDQ3bQBDQ6~Q5e!tY&4]!0el$BE!#:4$SBFO2SBGQ5ZO4SBHQ61O3SBIO3SBJO3SBKO3SBLO3SBMO3SBNO3SBOO3SBPO3SBQO3SBRO3SBSO3SBTO3SB!,Y|B!+CB46HQ!-fQ'xO!-fQbQ6LQ:C!'{M$BV!s4'!-fL'BW!+v{1O!sF$!-fL,B>Q5TQBTfp!sw1SO2QBW!+tq/!sb%T!sb1[QBS!,tB+O!-fG/NO1!s0,f>!-fG/!sB$!-fG0O!,tBM!vv6!,tB&!sr$WO1O1SBX!v}[I!tu-6U!,t#%!s8-!,t#%!+k,26UO2SB!-d=%!sC4[O2SBZ!,sW$9mQBY!s+$ZQ6^Q9mQ9m!,sW%9mO2!,sWC!w#5!%=q&!s6'!-cF&Q!-^d;6oQ6pQ6qQ6!%qpB6{Q!-XD,Y!#Pv$BO!,n@~!,n@,P!#ca%6LQ:!+uX$SB[!-VID:W!-VI>!{4%[!{40B?QBRf5!|l4ZO2SB\!s4'\!sz$!|d4B?!sr1BQBQf2Q!,i:$:CQBAO2QB\!tS5BB!|a1_QBP!|a0!-W2,N!#ER'NO1fJ!-W2/!|a0!s9%!|ai!sr%WO!-W2eN!-8`%!-Vl+N!-92-!+uw276O2SB!&;^%!sC4:O2SB^!|^&gQB!s+%^!|^$gQ9g!|^'g!|^E!v|6Q!-VD-!|^%!-91-!vlH!-9--!&cn6!&OT8!-91,!-PZa7K!$V<0B!&mM+!-HXV!s+$!&lP`1OQ7\f1O2SB`Q!-F&o;OQ!+,z7!#cd'!#PG$!$?/+1YO1f;!+-&-K!|B%A!{LY!s+$!#5,UB[!-E[D:W!-E[>!#4z$_!#3M0aQBO!#3M-!-E[:F!-E[27!+krN!-DrO!-Da77lQ7nQ7o!|_h!|\B!-A~`7q!|\2a!|\,!-=Z~!-=Z67y!|S%bQ!-;nf!|J2!|,+!|T,!|K/!yP';fw!|H2!x]%!|H~!|H4!-;nC:W!-;n>!|H%a!|H1cQBN!#<o/!-;n,N!v3+NO1fB!-;n/!#FR0!s9$!#FRi!sr$!#<oa!tr,!-;P0!s8%!#<o&!,33184O2SBc!#<o%!sC38O2SBd!#<o%jQBc!s+$dQ6^Q9jQ9j!#<o&j!#FOE!v|5!-;$/!#<o$!-;$$!-8TG!vl%8<Q8=Q8>Q8?!#FO/8@Q!-5f,YO1f}!#FL~!#FL6B[!-5fD:W!-5f>!z{%c!z{1gQBM!z#T8HQ8K!+|Z1!~F,zO!&C'Z!#F{'5`O2SBe!s4'fO2SBf!uC6g!uC1nQBL!,T}J!$/z1!/_I$Bg!$29,B!$Tt'!,U,O!vkM!--8O8We!u09!,<p$Bi!u0/j!,V5+Bj!,V53Bg!#c?&!s<0iO!,V5&Bh!,V51!t+/!yDUeQ!,|x&:6Q!,,?-!#4W'p,!+IO'!ya0ufw!,,9&MO=!ylY!,QHABj!xT<SBkO!,QH0[Q8qQ8rQ!,{qC!u|6tQ!,zQ0wO2SBl!uJj8xQ!t{0!#QI2m!#Z>%!#Z|5n!|R1oQBK!#]<XQ!uD[!t|,Be!tt;o!#S40CQB!#R+&BiQ2HQ1mQ!,yk'!}|/!,ypN!+zG6!&veA4!,<n657O2!,y~+!sJ39}Q!,y`V<}!,y`3GO!,y`b8~Q!,yGN!-=IV4jQ3|!/ef+O6!#m;d!#lq990!'POG!'P0D!'Pq:X!u`E!/hH,!tXE!,yd^!%&{9<O6!,y|D!,y$L!'2[%!,xr9!'2cg!'$i6B!#UpE!#LF$98f3O2Q4x!#qK+=<Q4wQ1ZQ<e!'QJ%f>Q1Of9!+f4'!,xI+3`O2f7!#ww%]f7f9O2f6!sL%ZQ7dfA!sV/8!,xy'9f:O2SBm!s`'QBm!#3y,!sQ$!,x{Q!#r|H!'&iA!s+$!#X1%:@!#<\;!#ik+!#X-/!,9:2f9f>!,C%+@p+0!#77$MOC!#86,!#soM!vG$i!$G0$9>QBi!,x:0BV!,x:'B!%L8%!v}+f!v}0QBV!,x?6!#dM$C!#:n0xQBIf:!#H0I!,x?H:W!,x?>!#:N$x!#:N0HQ61!+k]+!#kK+BEO2SBn!{7$D!#jP'OO1!#:QZ!sp$!$;Vc8Q2H!tj$O3SBo!/]h/!$%]D2D!$;^$!uR%pf!+y[$128Q!#po\DQBn!#nj-eg03>eSBqQ3bQBqQ6~QBnO2O2g03?m!sS$!vVq!#;W9z!$}?`!vN$4]Q9`O1SBrO2Q3:QB!+eQ&!scA!w^&!$,p$F!si&s!,:/+!&q,DB!-AQ$}!{z$OQBr!&q,$!w~%u!$zI$BuQ!s{$!$-h/SBv!#v9-!~}$O2SBw!xMYO2O6Q2D!#o_&G!#o_:H!|b0!,qi89IQ!,pi'MQ!,pV&H!,pV4:C!,pV$Bx!,pV,BxO1!#zc460O4eQ!,pQ$B>!,pQB!,mP+!sc$!,nA'BUO3O4SByeQByQ!,pE1PQ:W!%W0$!,pE-BH!$$W2!$$i+!,p3W!$&B'B?Q9QO3SBz!$B:0!s$'SB{!,ol0PQ:WQB{O4SB|eQB|Q!,ol1OQ9TO2SB}!,o^4K!,o^1!sJ$Q;@O!,mn'B~eQB~eQ9YQ:[!st&^O3SC0eQC0Q47Q!,i~$!,ib7!+zI$C1!#rL+Q!,ib&C2O2SC!$b/$ZQ6C!#\~+QO!,iP%C4O2SC5!s~0!{?%!s~&!zX$!s8+Q9nO2SC7O2SC8!u3%C9O2SC:O2SC;O!,iCT!,16'C<Q!,0|-!#_i'!+LN&!#?10SC=!%?%+!,,?'C>!,,?/?L!s[3?!#5D%!,hw4PO3SC!,YwY!ubBC<QC=QC>Q!tM+9{Q!,fd1PO!,fdbC;Q!,fdI!t^5!,fd9LO!,L@x!tO4!#FjA!,e}O!#m},!,cW~!,cW=BbQ!,bdxZO!'qy%CA!{H$P!s;&!$9f&SCB!#nT2!$iP+Z!#nT8<fxf}!+=3$L!zG%!,bd_C3QC:!s/$1QC2!zG\CB!u6,!0j]P!ta/!zE\!zBB!$#LC!#~w,!,`A~!,`A4B`Q!,_JiCA!#MP2Z!#~[>Z!ya&z!ya0!#u7Y!ya&5QC9Q47Q6CQC4!ya]A!u6,f~!ya~!ya0Q:;Q!,]p3!+<L$CC!t_g!vB&8!'<G%C6QC7!#8F\!,]p&ZO!,]p/Z!#8V$C!vT~!vT2>Q!,[:3!vT$!t_jO!,[7<Q!,[2'P!%vt%>MQ>N!%ua,CD!,Yh$C!,Y?%C!,Y?:CD!,Yh$C!,Y?%CF!sO>WO2SC!'-x%CG!sO>XO2SC!,Y?%CH!,Yh9CD!,Yh$C!%_?%CI!,Yh7CJeQCJeQ:JQCDQ:RO2SCKeQCKQ:TQ:UQ>y!,Uy$CLeQCLQ47!,O}+TQ?8Q:]O4SCMQ!,P>-!s?$!,P>':f!,Sv$CNO4SCO!sP5:dO4SCP!s?6gO4SCQ!s?6nO4SCR!s?6qO4SCS!#Ef%TO2SCUO2SC!wJ$W!#Ek$:xQ!,PyC!'/T4;2Q!,Ls1RO3SC!#Tv[!tM4!,LsCZ!#FZ'YQCC!#GF5\!#GF9Z!#GF+!+ku'C[!#4>/!$K|$C\!#GX,!0WW1SC]!v$'<Q!,JH1TO3SC^!v$Y!s+$!,JH;?8!$EM$C_!,JH0C_!,JH,C`!,2C%?8!,JC-Q;D!'-`+!y4$!,Ip&!s1%!'-R3CMeQ47QCOQCW!,Ip;!/}}$Ca!sD$!,Ip?!-5W$Cb!#`?,!'c-%C!$kh$!,Ix,CaO2SCd!uT'a!sZ2SCe!zoUMQ!,D[&=?Q!+79-!yD+!#yc,\!$$F/f|p!+7-1=!xLYSCf!{QNCYQCZQC[Q!z&'!#@o>!'ylO!$cU@UQ!,C-/Cg!#C:'!+V:~!+V:41OQ;\f!y8$hQ!+Um`!#JQ4^!#JQ'i!xy3^!#CM5^!y#/@!y#%!sS$!{B&>!y#Y!s+$!~M&SCj!$k}$Ca!$wx$CkQ9>QCaO1SCl!,>64?8!$/#$Cm!sU&n!~n,m!|t6o!~s':fO!,>84CN!'n_-!~~%F!sB-SCp!#34'Cp!#345O!#34$PQCVQ47Q!,=l$!+t64TQ!,=T/CqO2!{y_Q;sQ!,9D-TO2SCr!wSe!u9$jQCq!#3oM!,7xN!'SH+T!,7sG!#5#5{Q;|Q!#<`~!#<`%!w:5<0Q<1Q!#;%fQ6WQ<3Q<4Q!,2WC!ux/!,13T<:fZf1Q!,+oO!#>\+sQ!#>J-!#?H']!#?H9t!#?H+!#?k&SCu!#?H/\O!%6~/?!0=]2CvQ!,#2N!s+$!'GFGC_!+~}$Cw!#>|-!+~}CTQ1YQCwO1Q!+~c:!#EG$!+~c,!+~U-!sC$!+~G&!s1%!#3H4P!#3H$QQCU!#?V%!#?>'CcQ!+K>7U!+}o'!+}Z;CdQCe!uM%!sf5!uM%aO!+Ig3Cx!#4F`!#^HA!+IgO!#<o-!+x&~!+x&<ChQ!+v?oC!+=e$!#<H&!$ru'!#<wU!#YM$Bp!#<~1!{~%!#8Qc<XQC!+d:N!+tsXT!{O$!%LM%CfQCjQ6WQ<mQ<nQ!+m1C!tM0!+keOQ!'[j'Cb!'[j1Cb!+92+V!+kU@!,y\$Cy!'[|$CzQ!'[B'Cy!+9J$C{O2SC|!}:%!sG2!#@5'!#@2$}Q6]QCzQC|!sO3<yO2SC~!'[|$Cz!'[|KC{QC~!'[|bCyQCy!$On%Cy!+9J8C}!#ZsBsQCtQCuQCv!#IED!+9JR!+g#a=4Q!+ff7=6!$72{!usA!+aq$=;f3O2Q==!#;b-!#40K!+`ID_!#I{%!#4<+_!#4<6!sA+!s],!#4F,!+`C2}!#4:'D!|-%!#mNY!s+$!#=j8CkQ!#J0&Co!#:x>nO!+_x<!#=G$!+_x,!+_j-!sC$!+_\&!s1%!#=G4Q!#=G$RQCTQ47Q!+8~$!'|i4TQ!+8k/D0!#Iia=UQ=VQ!#I\j=QQD0!#6bM!+4dXT!+4dG!#I\4!+4d$!#I\~!#I\;!+4d$!#I\j!+4T$=Y!w0O!+ZZM!#:l$=[fZf1Q!+1LF!#74-!+-#xC_!+-#$D1!#H8/!+-#B!}o$D1O1Q!+,o:!}o%!+,o,=!sC3!+,S&!s1%!}o5R!}o%S!#p2%!+,=$!'jC4TQ!+,&/D2!}ocoQ=r!}omiQD2!yeO!+$oWT!+$oG!}o5=tQ=u!}o~!}o>=xQ=y!}omzQ={Q!'{mC!w00!'zIS>0!}o$!'vxF!}o/!'sIxC_!'sI$D3O2QC`!}_&i!}_93O1Q!'s9:!}_%!'s9,!'s'-!'Cr$<!}_+!'ru6CS!'ru2Q!'rn'!sf$!'r,%!'rc&CNQ!'rc4!'r9+SD4O4SD5eQD5Q!'r2+!'Q]%4!'nz93JQ!'nh&SD6Q!'m6'D4p+0!&pH&p!&pRATO!&pR0!s6-A!s6'!&pR0D7!s,%8!sN&!%xv'!-|P'D!'1E,!'m62UQ28Q!'m1E!'m%'!'ly'!'lq'!'li'!'la'!'lY'!'lQ'!'lI'BF!s8'!'l4'Z!s/'!'l='f!s/'!'l'->O1Q>YO3SD:O3!s$AQ!'gY/|Q2]QBF!'XO%!'i=1wO4Q!'g\$SD;Q>EQ!']@4!']-+!']@,!'\n$SD<!t>+!'\a0:fO4Q>eO3QD<Q>jO9SD=QB{Q3IQ!'Xj3!s@$O4SD>O!'Xj%Q!'Xe1!ye%!'X`,Q!'X[$D8O2QD4!'X[/D>!'X[$Q!'Tr<Q>wQ?>Q>zQD=O1SD?!'S77Q>|Q>}QD?O2O!'R{%D@Q!'GHBD=!'GHB2!tD&AO!&w{&!'GP&5!s@&BO!'NJ6O!'R33?AQ!u20D@Q!'IE+BO3SD!'F+A!t{/D!t{5AQ!ts-!$N'$Q!tk:!%ZbIW!},&Y!&&c$DD!'0&[X!%]:/X!#N<'X!%]:-X!%]:2!sN$!%]:4!s=$!%]:/!s8'!'/a<Yf1O2SDEO!'/dF!wy,I!wy=!sr3!wv0Y!sa$!wv,D!wv6I!wv/I!s\%!wv4!tW'MQD?!'Ld,D@Q!'Gh0!tL0Z!sV$=!'CX6!'L0'M!tL/!'CX%!tL2!y<J[!y<&]!y<&F!y<\\!y<0\!y<+\!y</\!y<3\!y<9\!y<4\!y<>!'>k2!y0:!'KX'Z!',AN[!#;m1[!#;m1[!#;m4GO!',A+<H!sD/!$6^&QD?!'KX,!zX,JQ!'A/?]!u7&[!u7O\!u72\!u72\O!'7wE!#pC&!uC7SDH!|=0F!zo+!'KI&DH!zo-DH!uA%!zo3!v&3NQ!'D~2!v&0^Q?Y!|60!'BK+!'IA'Y!|6/!'BK%!tE0!|4J_!|4&a!|4&I!|4\`!|40`!|4+`!|4/`!|43`!|49`!|44`!#6JCa!'?,K!wS0!'Hl&`!se5!w\0aQ?`!x{0I!w\+!'G%'`!w\/`!s\%!w\1!sx/bQ?b!xV0!'>n+!'D|'b!sx/!'=-%!sx-!xT??w!x:\d!x:0d!x:+d!x:/!1pI$4Q?z!w~,d!w~4d!w~De!'D,Td!#34%b!#34Nc!#341c!#341c!#5E4J!#37,?u!#5E8!x--!'-h+!'Cv0c!tuOd!tu2d!tu2d!#5'=@1!#4t8K!#4S-K!w;$!y\1!u6$!'43,!'CJ3d!&Bj$DL!sm%!&BP&!'3t'@5!$uB$1Q@6O!'A@,!'2]&!'A=&!$oL$!$sD'e!$sD%!s$$!t]'SDM!'AQ1!th3!vx+d!vxOe!vx2e!vx2e!vx?7!vx9N!'AN,DNp+01fQD;!vx3!#6o,e!#6o%!2xD$SDO!uP+!'AN3e!'AN+DP!w:-=!w:&!#uu4fO1O2SDQ!$6b$D!&M%7!sJ&S!wl/!#;S'f!$,;'SDT!w~>f!w~-SDU!uf+!}{%!'@O$DM!'@O%D!%IR$!v$3f!v$&h!v$&V!v$+!'@O3f!z<&W!v'%X!&PO2h!&Hu5gO!';a2DY!'@F;!'+'$DZ!v38g!v3-[!v3>g!v30\O!';+/Df0QDQQ9>QDQ!'?a,!xn0!xT5DQO1Q!wr'!wX'!w6-!&MF%DXQ!'?K6g!w$&i!sT$!t7+!'?H+@W!ue6h!ue+!ub>h!}o7!u_$Sf0QDWQ@8QDW!u_/!xM/DW!u_,!w\$Q@KO1Q!wF'!w+'!vb/!'<'$!'=GLi!tt%!'$MQp+01j!vQ%@Y!&_^O@ZQ@]!&}yC@`Q@aQ@bQ!&|4i!$GBE!#|V4!'81cChQ!'7BE!&yx>Up!&yxk@!3+q+O2SD]!$,0$D]!#|H&!&ySS@kQ@pQ@lQ@q!{x&k!'5^E@wQ@xQ@yQ!&tk'@SQ@VQ!&rL~!&rL'@mQ@rO;Q!&qbPA2QA8QA5!&h-S2!#3<+!&p3$QA;QA8Q2IQA5!0dx%O;Q!&mjSA@!t#-C!#7Z$^!t&$F!t&$C!0e|&D_!#4>2m!#4>'SD`!uGSD^!#5>+D`!uG%IQD_!s3%;Q!&jM7!&j$`!&iz9!z-$!&iA$O4QAL!#H$'!sQ%!#H$-!s8+O5O;Q!&hz7F!&hz5!&_$,G!&h`l!&hZ9!|M%o!uE'O!#JG+o!#JG3!s8'SDa!#JJ31SfIf1O2Q!&h$CAS!yY-V!#:a?n!%9p&DbO2SDc!z-%dQ!&f6'!&et,F!%0f$Dd!vJUQDd!&et1!&en6AhO4SDeQAQ!vB,n!v0+f!vE,!s;,gO5SDhO;SDi!#Mo0FQ!&e23DjO!&e2&!&d}9G!#>S'Ad!#I5,@!va@o!#>D;bf6!&cV2DiQDjQ!&cQJDd!&cQ%Aj!~Z$V!$XO$DkO2QDcO2QDhf0Q!&aw'iQ!v[%AQQDkQDfQDcQDg!&_P&qQAuQ!&^r%h!&a?5!&^X8At!&^O$A~O8!&^h&hO2!&T\+iQDe!&QO+AQO!+Cf&!tW$O3e!$J8%AVQ2!%iY'IQ@@!uB$!%iZ,6V!uW%!#9ZA!&UNS!%MfS!%=>?<Q3?Q!2WS'!%O@-C!&D#GZQ!2q0&!#E5$Q!0vk0f0!&`h+7!#EZ%faO!&YNZ3QDfg03A<!|\-!v}S!$vX&!$<r&!tf$2!2T{'!&[C+!$twZ2!%=%$2H!zt%!yI,Db!yI+f0QDaO!%ouH!&[`oBoQ3|!'A8%3<Q;!2cFTBpQ<Sf0!#:E$!&[`+!#:^$!&[`^Dcg03BK!vE$!v/RBtQ!%C?+!x0'`!y}\!x0-cQDg!&\g0@f1Q!&\b6!&\O'!&\<'!&\%'!&[i'B7Q!&[:0!&[8-!w/$!&[21!t_$!&Z]$!&Z{@f!s+-!&ZZ%!s+$h!&YQGi!sLH!&ZEc!tl$!&Z8%!s+$!0<9$n!s+$o!s+$!$PN$q!s+$r!&S=,B=!&Yc+t2C!vK%tf0O1!&X\/!11v$!&Vq-L!#=1%L!#=1'L!#Ux'!s0$A!s0&O5SDl!&V3LN!#T6%P!#T6%!&V3AP!&V3NSDm!u:%!u7%Dm!&K52M!#^i%!1na;[Q!1mu$g03CWSDn!#]u-oO3SDp!&Ko>!&K^-3JQ!&KY$BAO4SDq!&Ib$DrO3SDsO3SDtO3SDu!}iB!$cY'!24\'DvQ6!${{6!0/%&O!$bm0Dw!$cY+!1xV'DxQ!1xD-D!/IL2D!&JJ6vO!&JJfDoQ5OO2!s1'!&JG'Dz!%lS1M!sF$!&JG,DpQ5TQDtfn!st1SO2QDz!%Nb/!sb%T!sb1[QDs!&&s+M!&JG/!{70f<!&JG/!sB$!&JG0M!&&sMDvQDwQDxQD!&JG8UO!20BeL!&JD3L!&JD-!yA&!}h+2SD{Q!%L3'!sc'SD!$[0%!sC4[O2SD}!&',$D{QD|!s+$}Q6^!s/${!&',%D{O!&JVI!w60!&JV/!tm$!&JVZ!%t55{Q70Q!%W,Z!s+$!&&xMNQ!&JF'!#3n$!0B`;[Q!0At%!#3i0~!|'%!&JxCD~!&Jx>!{e%[!{e0B?QDrf3!}B4ZO2SE0!s4'!&Jx4!sr$!&Jx-DpQDqQ61!{]T2!&eUug03D^!%bh,!#HS'!#I2D!-~x'!#H}FB9!&e~&!,;:$sO!&e~8UO1f9!#5~ZSE1Q2DQ!wT+BAO2!xF5Dq!wR0!%^2DK!%^2'F!%^24Do!%^2$E2!%^2,E2!%^21!tG$!%^2-Dp!%^20!0LJ-D!%\v'QQDuO3O4SE3eQE3!%]x2NQD~!%]x4DqQ!%\q$SE4!%\_0NQD~QE4O4SE5eQE5Q!%\_1M!%\_$E6!%\_4I!%\_1!sJ$!}],!/ty;[Q!/t5%!}]0E7!0L41E8eQE8eQ9YQE7!tY&^O3SE9eQE9Q!%]D'!$Kr+[O2SE:Q!1I~$9bO2SE;O2SE<!sM1Pp!&3O'E=Q!%]e'O!%]e&E>O2SE?!s[&4U!$dO+OO!%]e%E@O2SEA!s~0!zk%!s~&B!#8;+O!%]e&ECO2SED!uT&EO2SE!sr$G!%]eU!$Il'EHQ9!0H&6V!#@H8EI!#@H+!/i_'EJQ!/iM-!#q^'!/iM9EK!#Qs1!%@D+NO!%I8xEHQEIQEJQ!tJ+!%]q4!tJ\!%LQ$E<QEG!s/$:QE;g03EE!zl$Og03F3!s1,hO3Q1[O4Q3Ig03GMg03H3!,4L$7QE?QEF!s/$=QE>!uKT!%M>,!zR%X!$kF,!s8+!018{!t_4!${NA4!-{M3!0F;5!%WuM!0;9f!&s~:q!#:]D!#tx,!&,'D!-H}D!1}j,!0F;+!%$>~!%$>;7`Q4s!2lr'2f!$>2$9:!0FE$:9O2Q!0F$<!#=%-!#w+3!%b?YX!#]{%SEL!#7;/XO1!%%,4XO!%[V=XO1fvfxf{!%?&$J!~g%!%b9_EAQEEQ47Q4UQE@!}z\EL!u6,f|!#5n~!#5n/!%[V&;8!tMg!v0&D!$j8%EBQEC!#5+^!#;X$!xm$!%[D+X!#^`$A!vB~!vB2!%[D5!z9&!t_h!%[DGN!#AU=!#L45EM!%[[$EN!$#e$EN!%Za9EM!%[[$EO!sO&O!sO>WO2SEP!sO&P!sO>XO2SEQ!sO&Q!%[[9EM!%[[$ER!sO&R!%[[7ESeQESeQ:JQEM!%[[$ETeQET!%[[%!v>%O!v>>Z!v>4!%\5$EUeQEUQ!%\5-R!%_S1!su6!,SA$!w52V!%\Q,p!%\Q$EWO4SEX!$s+&g!%[/D!%bW4!$on%!%xOl!$on:!%F`5!%YP3R!{G[!s+$!%YM;EV!%YM$EY!#Sz$!$x=&EY!%YM+!%YJ%EVQ:p!%MU5EW!%MU-RQEV!%MU+EWO3SEZ!$m@$EVQEZ!$m@4EX!$m@$!$m6+!sj$!$ls$EWQ>?O3SE[O4SE\eQE\!$lmO!s/+2!,\r0SE]Q!,[b,>IQ>JO3SE^!$fK%E[p!,;Q$!zA6x!sg%_QDn!$l&2S!$l&~!$l&55O!s8'!$l&3BA!tQ,5<!tQ,6Q5=O1Q!$kyE!,T5%Q5vQ>_Q>aQ>eQ!,I&%Q>iO9SE`QE4!$j^7!s@$O4SEa!$j^:E]QE^!$j^5E_O2QE[!$j^/Ea!$j^G!#3C$!,;W;[Q!,:k%!#3C0bQ>zQE`O1SEc!$k;>EcO!$k;'EdQ!,:i?EbQE`!$O0+!,:O4EbQ?2!tD&e!$Ih&Eb!sd%?5!s@&fO!$iN6O!,>H9S!uo=D!uo7gQ!ug0EdQ!$fu'!#3y$U!$WjAUQEg!u^/!#oJ,S!$tz,!,AN5EgQ!um-g!ss&!ue9!$W;?!$ksUp+01V!$2p'!,5S0O!$jIA!w/%U!yx>@!w/6h!w/4!$ok?Eh!yS0!$js4Eh!v\/h!s\&!v\3!u%0V!u%=!s/&Pp!#VC%!s6%!#VS+!s6&A!s6'!$R24!ud1iQEc!$l3,!ym+!#u#'X!ymBXQEi!ym:V!ym&X!ym1!$l^&Ei!v7/i!ss&!v71!ye@R!yeYZ!$k15OO!$k1OX!yj>K!w+4QEc!$j5,!}p,JQ!,3?`[Q!,2S%!xA1j!zO0!,2%+!$i,&Ej!w>/j!t9%!w>3!tz3!,5G&\!x}B\!u'&Z!#55=G!u'6k!yZ:Z!yZ&\!yZ1!$j&&Ek!uB/k!sP%!uB0!yX@]!yXY^!$cU:!4\fM!v{/V!$m&@!,/UC[Q?!#I-4SEl!xw0!,-,+!$i%&El!v[/l!t9%!v[1!tU/`!tU&^!#4LH_!#4L1_!#4L1_!#4LEm!y+:^!y+&`!y+1!$jX&Em!uO/m!sP%!uO-!y&@c!y&Yb!y&;c!$iYTb!w0&`!x_>a!#3m5!x\-!,#6+!$h]0a!sy>k!wH6n!vh/n!uF$!vh1!t=%!+vC+=Q?!sM$!$GT&SEo!,$z2!sS/!tj/b!#3:=J!tj6p!$eV,Ep!tC&!,t;&!to2!$ke+>Q?yp!+|&'O!$c=/Eo!+w`5!$hO,?!xZ%f!sa+!+tq'Q!+td8>Q?x!t;/Q!+<+=DV!z8Yg!z8;h!z8Gf?!$P75!$bx,@!$P7]!vJ$!$O54Bf1O!+2-&!4bK?!w2%!$NR'!wO/!$K#'f!tg-@:!t93A!t9-f!t95SEq!$M2'DL!xa,!uv/!w'&!xa/bf0!tN+_!$LO$@:QEq!|,%!$>=$9!$>=0!$>47!$=z&!$=tG!$=J~!$=J~!$=J3QDlg03HYp!$/e%6!'l}+g03Id!s2$QE1O2O!2hC$tf0O1i2u1si2v1li2w1gn200112u01021112v1112!$/]$u!s[$sf0O1!sL3k1112!1^[$ui2x3Hh!'B+$xi2y3Hl!tu%yi2z3R!s@&z!s+$!$A~$zi2{3Cp!28R${i2|5C594!v>%|!v8+0!v^9i2}5C593!uI%}!vg7!sU1~3C1!sS%~!sSD303C!tW%30!sS=i311!u@$31i323_H4!sX$2i332MP!s2$3!t9E42MS!sR$4!sRE53_H!|A$35!sSE63_H!{e$36!sSE73_H1!sS$7!sSE83_H!v<%8!sSE92_H!sR$9!{y?!vc%:6USTRM8!s6$:i3;!s6%1!s6$;i3<5UWIN!s5%<i3=4UPB!s4%=i3>3US!s3%>i3?3US!sm%?i3@5Hpend!tT$@i3A3Hb!z3$3A!y|D3B3Hbv!sS$B!sS?!{;%0139i3C2HD!s2$C!v<ED3HPB!sS$D!sSEE3HS'!sS$E!zT?F3HL'!ur$Fi3G2P!xF%Gi3H3P1!w~%Hi3I5Hroom!s5$Ii3J5Hb!+#W%3Ji3K4HBR!sR%Ki3L4regs!s4$Li3M2d!s2%Mi3N3me!sj%No").
Qed.

(* ------------------------------------------------------------------ *)
(* _tr_align's own part: the two sends, up to the jump into bi_flush    *)
(* ------------------------------------------------------------------ *)

Local Ltac ta_fin HBR0 Hms Hfr :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|];
          split; [eapply BR_eqst; [exact HB|]
                 | split; [rewrite (Hfr 10%bv) by reflexivity; assumption
                          | split; [rewrite (Hfr 1%bv) by reflexivity; assumption | fr_weak Hfr]]]
      end
  end.

(*     (        ): set_* as upd4, for ta_head case 3 (closed; each by destruct s; reflexivity) *)
Lemma set_bi_buf_u4_r30 : forall s v, set_bi_buf s v = upd4 s (ds_pending_buf s) (ds_pending s) v (ds_bi_valid s).
Proof. intros [] v; reflexivity. Qed.
Lemma set_bi_valid_upd4_r30 : forall s A P B V v, set_bi_valid (upd4 s A P B V) v = upd4 s A P B v.
Proof. intros [] A P B V v; reflexivity. Qed.
Lemma set_bi_buf_upd4_r30 : forall s A P B V v, set_bi_buf (upd4 s A P B V) v = upd4 s A P v V.
Proof. intros [] A P B V v; reflexivity. Qed.
Lemma set_pending_upd4_r30 : forall s A P B V v, set_pending (upd4 s A P B V) v = upd4 s A v B V.
Proof. intros [] A P B V v; reflexivity. Qed.
Lemma set_pending_buf_upd4_r30 : forall s A P B V v, set_pending_buf (upd4 s A P B V) v = upd4 s v P B V.
Proof. intros [] A P B V v; reflexivity. Qed.

(*     (        ): ta_head, case 1 of 3 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma ta_head_r30_1 : forall mem ds regs,
  ds_bi_valid ds <= 6 ->
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom)
           (mkst R ((waddr! AddrU.f_bi_flush) : word) m1 s6u_rom)
    /\ BR6u F mem0 S p PBL m1 (send_bits (send_bits ds 2 3) 0 7)
    /\ getr R 10 = zw S /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs A1 HBR0 Hbinv Hroom P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (sb_nb_range ds 2) as Hnb.
  rewrite tr_align_eq in Hroom.
    (* both sends keep: bi_buf |= 2 << bi_valid, bi_valid += 10 *)
    rewrite (send_bits_keep_eq ds) by (unfold Buf_size; lia).
    rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
    rewrite upd4_bi_buf, upd4_bi_valid, upd4_pending_buf, upd4_pending, upd4_upd4.
    run_c_open aC 80%nat [false; false; true; false; false; true; false] [RVal (EVar 36); RVal (EVar 35)]
        [(10, EVar 32)] [S; 0; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] NoVals. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ta_fin HBR0 Hms Hfr.
    st_eq; [reflexivity | reflexivity
           | unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity] | lia].
Qed.

(*     (        ): ta_head, case 2 of 3 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma ta_head_r30_2 : forall mem ds regs,
  ds_bi_valid ds > 6 -> ds_bi_valid ds <= 13 ->
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom)
           (mkst R ((waddr! AddrU.f_bi_flush) : word) m1 s6u_rom)
    /\ BR6u F mem0 S p PBL m1 (send_bits (send_bits ds 2 3) 0 7)
    /\ getr R 10 = zw S /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs A1 A2 HBR0 Hbinv Hroom P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (sb_nb_range ds 2) as Hnb.
  rewrite tr_align_eq in Hroom.
    (* the 3 bits keep, the 7 flush the old bi_buf *)
    rewrite (send_bits_keep_eq ds) in Hroom |- * by (unfold Buf_size; lia).
    rewrite (send_bits_flush_eq (upd4 _ _ _ _ _)) in Hroom |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0 in Hroom |- * by (rewrite upd4_bi_buf; exact Hnb).
    rewrite ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_pending_buf, ?upd4_pending, ?upd4_upd4 in Hroom |- *.
    rewrite bi_flush_eq0 in Hroom by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite !upd4_pending in Hroom.
    run_c_open aC 80%nat [false; false; true; false; false; false; false; false; false; false; false; false; false; false; false;
                     false]
        [RVal (EVar 36); RVal (EVar 35); RVal (EVar 34); RVal (EVar 33)]
        [(10, EVar 32)] [S; PB; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] NoVals. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    assert (E : (Z.lor (szwrap 16 (ds_bi_buf ds)) (zaluw ALU_SLL 2 (ds_bi_valid ds))) mod 2 ^ 16 = sb_nb ds 2)
      by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
    ta_fin HBR0 Hms Hfr. st_eq.
    + f_equal; [f_equal; [lia | exact (byte0_eq _ _ E)] | lia | apply byte1_eq'; exact E].
    + lia.
    + rewrite Z.mod_0_l by lia. change (wrap16 0) with 0. rewrite Z.shiftr_0_l. reflexivity.
    + rewrite szwrap32_small by lia. unfold Buf_size. lia.
Qed.

(*     (        ): ta_head, case 3 of 3 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma ta_head_r30_3 : forall mem ds regs,
  ds_bi_valid ds > 6 -> ds_bi_valid ds > 13 ->
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom)
           (mkst R ((waddr! AddrU.f_bi_flush) : word) m1 s6u_rom)
    /\ BR6u F mem0 S p PBL m1 (send_bits (send_bits ds 2 3) 0 7)
    /\ getr R 10 = zw S /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs A1 A2 HBR0 Hbinv Hroom P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (sb_nb_range ds 2) as Hnb.
  rewrite tr_align_eq in Hroom.
    (* the 3 bits flush, the 7 keep *)
    rewrite (send_bits_flush_eq ds) in Hroom |- * by (unfold Buf_size; lia).
    rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) in Hroom |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0 in Hroom |- * by (rewrite upd4_bi_buf, srl2_val by lia; lia).
    rewrite ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_pending_buf, ?upd4_pending, ?upd4_upd4 in Hroom |- *.
    rewrite bi_flush_eq8 in Hroom by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite !upd4_pending in Hroom.
    run_c_open aC 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; true;
                     false; true; false]
        [RVal (EVar 36); RVal (EVar 35); RVal (EVar 33); RVal (EVar 34)]
        [(10, EVar 32)] [S; PB; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] NoVals. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    assert (E : (Z.lor (szwrap 16 (ds_bi_buf ds)) (zaluw ALU_SLL 2 (ds_bi_valid ds))) mod 2 ^ 16 = sb_nb ds 2)
      by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
    ta_fin HBR0 Hms Hfr.
    (*     (        ): the machine state's set_* chain to upd4 form by rewriting (st_eq's change was 4 s) *)
    rewrite (set_bi_buf_u4_r30 ds).
    repeat first [ rewrite set_bi_valid_upd4_r30 | rewrite set_bi_buf_upd4_r30 | rewrite set_pending_upd4_r30
                 | rewrite set_pending_buf_upd4_r30 | rewrite upd4_pending_buf | rewrite upd4_pending
                 | rewrite upd4_bi_buf | rewrite upd4_bi_valid | rewrite upd4_upd4 ].
    st_eq.
    + f_equal; [f_equal; [lia | exact (byte0_eq _ _ E)] | lia | apply byte1_eq'; exact E].
    + lia.
    + apply srl2_eq. lia.
    + rewrite szwrap32_small by lia. unfold Buf_size. lia.
Qed.

Lemma ta_head : forall mem ds regs,
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom)
           (mkst R ((waddr! AddrU.f_bi_flush) : word) m1 s6u_rom)
    /\ BR6u F mem0 S p PBL m1 (send_bits (send_bits ds 2 3) 0 7)
    /\ getr R 10 = zw S /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs HBR0 Hbinv Hroom P10 P1.
  (*     (        ): which case, by lia (no rewriting of the goal) *)
  assert (R30D : ((ds_bi_valid ds <= 6)) \/ ((ds_bi_valid ds > 6) /\ (ds_bi_valid ds <= 13)) \/ ((ds_bi_valid ds > 6) /\ (ds_bi_valid ds > 13))) by lia.
  destruct R30D as [R30D1_1 | [[R30D2_1 R30D2_2] | [R30D3_1 R30D3_2]]].
  - exact (ta_head_r30_1 mem ds regs R30D1_1 HBR0 Hbinv Hroom P10 P1).
  - exact (ta_head_r30_2 mem ds regs R30D2_1 R30D2_2 HBR0 Hbinv Hroom P10 P1).
  - exact (ta_head_r30_3 mem ds regs R30D3_1 R30D3_2 HBR0 Hbinv Hroom P10 P1).
Qed.

Theorem tr_align_run : forall mem ds regs,
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BR6u F mem0 S p PBL m' (tr_align ds)
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs HB HI HR P10 P1.
  destruct (ta_head mem ds regs HB HI HR P10 P1) as (R1 & m1 & Hms1 & HB1 & A10 & A1 & Hfr1).
  pose proof (s2_binv PBL ds HI HR) as HI2.
  assert (HR2 : ds_pending (bi_flush (send_bits (send_bits ds 2 3) 0 7)) <= PBL) by (rewrite <- tr_align_eq; exact HR).
  destruct (bi_flush_run m1 _ R1 HB1 HI2 HR2 A10 A1) as (R2 & m2 & Hms2 & HB2 & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [rewrite tr_align_eq; exact HB2|].
  intros r Hr. rewrite (Hfr2 r Hr), (Hfr1 r Hr). reflexivity.
Qed.

End Walks.

Theorem tr_align_run6u_ok : tr_align_run6u.
Proof.
  unfold tr_align_run6u, A6U_TR_ALIGN. intros F mem0 mem S p PBL ds ra regs HL Hret HB HI HR HU P10 P1.
  replace (zw AddrU.f__tr_align) with ((waddr! AddrU.f__tr_align) : word) by (apply bv_eq; reflexivity).
  eapply tr_align_run; eassumption.
Qed.

End FXG.
