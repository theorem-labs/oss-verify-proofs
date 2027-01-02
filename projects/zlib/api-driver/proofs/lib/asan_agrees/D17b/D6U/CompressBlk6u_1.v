                                                  
(* [comment removed for export] *)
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6u_1 () := KReplay.lz_vm "#$`$C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3D6U?CompressBlk6u_13FXG4Walk2CI!un25Logic3and00C9!tAT2E17BitsLib2BRC:!u&]6Segs6u8s6u_segs!yf>Z02!t8_:TreesRod6uAtrees_rod_clear6u!w=x4PURE!v|Y6MemRel9!s7$_out!y-yGIC56Stdlib6ZArith6BinInt1Z2le!wR@1!s`>t!sB<3add!sC=pow!u^x5KREGS!{i82eq00C8!~QUPropExec4getrK!#4#C!#5<,!tL-4True01!y:Y:SymEx2Expr2zw!uT:x00I!uTU6CatSim6msteps!v?bmkst!#3%e7s6u_rom!#7h;4bool00!yu=ltbC!#8'q;ds_sym_next!x4Y9!x4%Tac6reg_in!{hyCLOBIK!vYA2!v<f=!tP'Model3PBB!s{f9Send!sw$4BINV!#=8r7tree_id00!tzf6ZIface3arrC!tvxfc!s~ydl!s~s>ds_lit_bufsize!v{m7arr_len!u#wpending_buf!#33vbi_valid!t&s9!t&%!u+v:!v3,!#DX`3BRH!shY8DSLayout8dsl_SIZE!snb=p!xV/!#<%8or!#GAZ!#CC%;sub_franges!vXa6BR_out!ukb;dsl_scalars!sqb:dsl_arrays!#8,fTreeM!s0$tree_len!toc9dsl!xQ$A!x1`6mappedC!#MS7notK!#P\B2!u>b<!wz$!#?G_!uA&4cell!t~<3nat!#Sk-!sE71!z>hym_buf!vp86eq_ind!|:a8BR_cells!vL`5!si%!#:Ppge!}y[!#Qq&Alength_code_!tq[!#Rp63R6u!sqj9trod_ok6u!ucb>tr_!uf-!#:vr=!vj/a!tzb?dist!w]/!sua<tr_!sx+!#?mt!tz+!umcAextra_lbits!uoh>tr_!sz-!xbt!t~/!usdbase!z`+!usj!sz-!ust!t~/!xhjd!xhvd!xh~d!xhh?!vh$!|U%!~Lj!sx+!~Lt!tz,a!#Xi<sub!sC<8ltb_spec!#Yp;8BoolSpec00!#?%+5Lists7ListDef6Forall02I!#=,X!#Xt$8sideco!#i+\!sn+c_deno!#ZRc3mkEC!#Al;app!#Yi<lis!#BQ>!sF%1!toc6NoVals!#\Cw3cbF!v_dF0'K!y%i5!snY!#du,4expr02!t^j1K!#vF?5Instr;branch_!sX$6!u8j3!snj!z<Z!#Gj%<cell_read_at!#Ig78!#Ig$_rC4!#4&%9micromega9SatDivModCZ_mod_nonneg!s,&!#4[;6modulo!sF<>pow_pos!sn&I!#k\<!#go<:pow!sf+!u/4:ZM!s1';!s_%!vW$!#yq=!~I%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!|#%!tXK!sQ77EnvRing5PE!}e%!stC3Op2!#q73!u'31!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#rS72eq!t\?bool!t\8!t:-=!t:0C!y1<4fin!#vn=mul!|W=of_na!#wp<9mod_small!z:F8!sJF5!xYE1!xYI3!spE3!spI!tbF7!#ur^3rdnC!#7Rb2ed!#\vC1!$1J:?!s<26BvBase=bytes_le_to_Z!#C[B1!#Bk_9scs!#Blh=!t^%_of_rev!}383and!#B4d7pins_ok!#5_<prod00I!#<vh0K!t6A1C!wg:3nth!}1F!{t7!#:e:!#6mD5Psatz06!sOK2!tLN!~`7!#;M+3!sD@1!v$F6!vh,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#6Q;;le_preorder!yp<:comparison!y->!sL/2!#4sD4!#43dvv!|cc8vb_goals!ur<3nat!#};g;LmatchModel8wb_range!s~sp!s~m!#V%$Tab!#g#/bound!t+o!#cL,!t&t!#aa/!t+u!#]r-!u2{d!u2y!#\<,!t&%!}Bc3vf!#;$c8f!}C&!#;qcrg!so$!#[>_6region00K!slg!#@=`7flat_ok!#[=<s!x2[!tv'sok!t/@fs!#Aac8!w]&!xNd;symex!#L]$!#\TzC!xe`9sym!$MS%1!zDasentry!#C]Z!t]5!#cK`3run!x+d!uH$!t]%!z-<6!#6V$!$Q/=N00C!$FA?;bv_unsigned!sPA5bv_eq!}Xaregs_ok!};b_reg!#5Udchanged!sndsr_pi!$/>Z!uJ&5sr_i!#4Jainv!vyc4s_pc!sh`9mem!#PA^!v-+_log!zNA4BvWf!#Zf9x!#N8-!s@-8eq_tra!wtb6s!$+a]!yP,:!$J5$_sub".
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
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma pb_read4m : forall segs mem P n (t : arr) i a,
  cells segs mem P 4 2 n (arr_get t) -> 0 <= i < n -> a = P + 4 * i ->
  exists bs, rdn segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb t i.
Proof using .
  intros segs mem P n t i a Hc Hi ->. unfold pb.
  apply (cell_read_at segs mem (P + 4 * i) 2 (arr_get t i)); [exact (Hc i Hi) | reflexivity].
Qed.
Lemma wb_read1m : forall segs mem P n (d : arr) i a,
  cells segs mem P 1 1 n (arr_get d) -> 0 <= i < n -> a = P + i ->
  exists bs, rdn segs mem (zw a) 1 = Some bs /\ bytes_le_to_Z bs = wb d i.
Proof using .
  intros segs mem P n d i a Hc Hi ->. unfold wb.
  pose proof (Hc i Hi) as H. replace (P + 1 * i) with (P + i) in H by lia.
  apply (cell_read_at segs mem (P + i) 1 (arr_get d i)); [exact H | reflexivity].
Qed.

(* [comment removed for export] *)
Lemma srl_eq : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (szwrap 32 (16 - bv))) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using .
  intros v value bv Hv -> Hbv. unfold zaluw. rewrite zw_srlw, u_zw. unfold Buf_size.
  rewrite (szwrap_small 32 (16 - bv)) by (change (2 ^ (32 - 1)) with 2147483648; lia).
  rewrite (Z.mod_small (16 - bv) 32) by lia.
  rewrite (Z.mod_small (wrap16 value) (2 ^ 32)) by (change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536 in Hv; lia).
  pose proof (Z.pow_pos_nonneg 2 (16 - bv) ltac:(lia) ltac:(lia)) as Hp.
  assert (Hq : 0 <= wrap16 value / 2 ^ (16 - bv) < 2 ^ 16).
  { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia. }
  rewrite (szwrap_small 32) by (change (2 ^ (32 - 1)) with 2147483648; change (2 ^ 16) with 65536 in Hq; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small _ (2 ^ 64)) by (change (2 ^ 64) with 18446744073709551616; change (2 ^ 16) with 65536 in Hq; lia).
  apply Z.mod_small. exact Hq.
Qed.

(* [comment removed for export] *)
Lemma byte1_eq2 : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof using .
  intros e nb E. rewrite <- (byte1_eq e nb E). f_equal.
  rewrite <- (Z.mod_small ((e mod 2 ^ 16) / 2 ^ 8) (2 ^ 8)).
  2:{ pose proof (Z.mod_pos_bound e (2 ^ 16) ltac:(lia)) as B.
      split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 8 * 2 ^ 8) with (2 ^ 16). lia. }
  rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
  rewrite !Z.shiftr_land, <- !Z.land_assoc. f_equal.
Qed.

(* [comment removed for export] *)
Lemma srl_eq' : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (szwrap 32 (0 - bv + 16))) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using . intros v value bv Hv Ev Hbv. replace (0 - bv + 16) with (16 - bv) by lia. apply srl_eq; assumption. Qed.

(* [comment removed for export] *)
Lemma szwrap16_mod : forall x, 0 <= x < 2 ^ 16 -> (szwrap 16 x) mod 2 ^ 16 = x.
Proof using . intros x Hx. rewrite (szwrap_eqm 16 x) by lia. apply Z.mod_small. exact Hx. Qed.

(* [comment removed for export] *)
Lemma pb_mod16 : forall t i, (pb t i) mod 2 ^ 16 = (arr_get t i) mod 2 ^ 16.
Proof using . intros. unfold pb. apply Z.mod_mod. lia. Qed.
Lemma pb_wrap16 : forall t i, pb t i = wrap16 (arr_get t i).
Proof using . intros. unfold pb. rewrite wrap16_mod'. reflexivity. Qed.
Lemma pb_small : forall t i, 0 <= arr_get t i < 65536 -> pb t i = arr_get t i.
Proof using . intros t i H. unfold pb. apply Z.mod_small. exact H. Qed.

(* [comment removed for export] *)
Lemma land_255_wb : forall (A : arr) i, Z.land (arr_get A i) 255 = wb A i.
Proof using . intros A i. unfold wb. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma sym_dist_eq : forall s sx,
  sym_dist s sx = wb (ds_pending_buf s) (ds_lit_bufsize s + sx) + wb (ds_pending_buf s) (ds_lit_bufsize s + sx + 1) * 2 ^ 8.
Proof using .
  intros s sx. unfold sym_dist, sym_d0, sym_d1, sym_buf_get. rewrite !land_255_wb.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite <- Z.add_assoc. reflexivity.
Qed.

Lemma sym_lc_eq : forall s sx, PBB s -> 0 <= ds_lit_bufsize s + sx + 1 + 1 < arr_len (ds_pending_buf s) ->
  sym_lc s sx = wb (ds_pending_buf s) (ds_lit_bufsize s + sx + 1 + 1).
Proof using .
  intros s sx HP Hi. unfold sym_lc, sym_buf_get.
  replace (ds_lit_bufsize s + (sx + 1 + 1)) with (ds_lit_bufsize s + sx + 1 + 1) by lia.
  symmetry. apply wb_get; [exact HP | exact Hi].
Qed.

Lemma sym_dist_range : forall s sx, 0 <= sym_dist s sx < 65536.
Proof using .
  intros s sx. rewrite sym_dist_eq.
  pose proof (wb_range (ds_pending_buf s) (ds_lit_bufsize s + sx)).
  pose proof (wb_range (ds_pending_buf s) (ds_lit_bufsize s + sx + 1)). lia.
Qed.

(* [comment removed for export] *)
Lemma lor_shl8 : forall a b, 0 <= a < 256 -> 0 <= b -> Z.lor (b * 2 ^ 8) a = a + b * 2 ^ 8.
Proof using .
  intros a b Ha Hb. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite Z.lor_comm.
  rewrite <- Z.lxor_lor.
  - rewrite <- Z.add_nocarry_lxor; [reflexivity|].
    apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_le_dec n 8) as [C|C].
    + rewrite (Z.shiftl_spec_low b 8 n C). apply andb_false_r.
    + rewrite (Z.bits_above_log2 a n); [reflexivity | lia |].
      apply (Z.le_lt_trans _ (Z.log2 255)); [apply Z.log2_le_mono; lia | cbn; lia].
  - apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_le_dec n 8) as [C|C].
    + rewrite (Z.shiftl_spec_low b 8 n C). apply andb_false_r.
    + rewrite (Z.bits_above_log2 a n); [reflexivity | lia |].
      apply (Z.le_lt_trans _ (Z.log2 255)); [apply Z.log2_le_mono; lia | cbn; lia].
Qed.

(* [comment removed for export] *)
Lemma forallb_seq_spec : forall (P : Z -> bool) n,
  forallb P (map Z.of_nat (seq 0 n)) = true -> forall c, 0 <= c < Z.of_nat n -> P c = true.
Proof using .
  intros P n H c Hc. rewrite forallb_forall in H. apply H. apply in_map_iff.
  exists (Z.to_nat c). split; [lia|]. apply in_seq. lia.
Qed.
Lemma extra_lbits_zero_iff : forall c, 0 <= c < 29 ->
  (arr_get extra_lbits_a c =? 0) = ((c <? 8) || (c =? 28)).
Proof using .
  intros c Hc.
  pose proof (forallb_seq_spec (fun c => Bool.eqb (arr_get extra_lbits_a c =? 0) ((c <? 8) || (c =? 28))) 29
                ltac:(vm_compute; reflexivity) c Hc) as H.
  cbn beta in H. apply Bool.eqb_prop in H. exact H.
Qed.
Lemma extra_dbits_zero_iff : forall c, 0 <= c < 30 ->
  (arr_get extra_dbits_a c =? 0) = (c <? 4).
Proof using .
  intros c Hc.
  pose proof (forallb_seq_spec (fun c => Bool.eqb (arr_get extra_dbits_a c =? 0) (c <? 4)) 30
                ltac:(vm_compute; reflexivity) c Hc) as H.
  cbn beta in H. apply Bool.eqb_prop in H. exact H.
Qed.
(* [comment removed for export] *)
Lemma base_length_le : forall lc, 0 <= lc < 256 ->
  0 <= lc - arr_get base_length_a (arr_get length_code_a lc) < 256.
Proof using .
  intros lc Hlc.
  pose proof (forallb_seq_spec
                (fun lc => (0 <=? lc - arr_get base_length_a (arr_get length_code_a lc))
                           && (lc - arr_get base_length_a (arr_get length_code_a lc) <? 256)) 256
                ltac:(vm_compute; reflexivity) lc Hlc) as H.
  cbn beta in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma zw_not : forall a, 0 <= a < 2 ^ 64 -> zw (Z.lxor a (-1)) = zw (2 ^ 64 - 1 - a).
Proof using . intros a Ha. apply zw_eqm. rewrite lxor_m1_mod64 by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(* [comment removed for export] *)
End FXG.
Ltac keep_mod_facts :=
  repeat match goal with H := _ : _ |- _ => clearbody H end;
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with
                          | Prop => lazymatch T with _ mod _ = 0 => fail | _ => clear H end
                          end
         end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma srlw_not_zero : forall v bv, 0 <= v < 2 ^ 15 -> 0 <= bv <= 16 ->
  zaluw ALU_SRL v (Z.lxor bv (-1)) = 0.
Proof using .
  intros v bv Hv Hbv. unfold zaluw. rewrite zw_srlw, u_zw.
  rewrite Z.lxor_m1_r. unfold Z.lnot.
  replace (Z.pred (- bv) mod 32) with (31 - bv).
  2:{ replace (Z.pred (- bv)) with ((31 - bv) + (-1) * 32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small; lia. }
  rewrite (Z.mod_small v (2 ^ 32)) by (change (2 ^ 32) with 4294967296; change (2 ^ 15) with 32768 in Hv; lia).
  rewrite Z.div_small; [reflexivity|].
  split; [lia|]. apply (Z.lt_le_trans _ (2 ^ 15)); [lia|]. apply Z.pow_le_mono_r; lia.
Qed.
(* [comment removed for export] *)
Lemma srlw_not_zero_mod : forall v bv, 0 <= v mod 2 ^ 16 < 2 ^ 15 -> 0 <= bv <= 16 ->
  zaluw ALU_SRL (v mod 2 ^ 16) (Z.lxor bv (-1)) = 0.
Proof using . intros. apply srlw_not_zero; assumption. Qed.

(* [comment removed for export] *)
Lemma srl_eq64 : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (16 - bv)) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using .
  intros v value bv Hv Ev Hbv. rewrite <- (srl_eq v value bv Hv Ev Hbv). unfold zaluw. rewrite !zw_srlw.
  rewrite (szwrap_small 32 (16 - bv)) by (change (2 ^ (32 - 1)) with 2147483648; lia). reflexivity.
Qed.

Lemma srl_eq64' : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (0 - bv + 16)) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using . intros v value bv Hv Ev Hbv. replace (0 - bv + 16) with (16 - bv) by lia. apply srl_eq64; assumption. Qed.

(* [comment removed for export] *)
Lemma base_dist_le_small : forall d, 0 <= d < 256 -> arr_get base_dist_a (arr_get dist_code_a d) <= d.
Proof using .
  intros d Hd.
  pose proof (forallb_seq_spec (fun d => arr_get base_dist_a (arr_get dist_code_a d) <=? d) 256
                ltac:(vm_compute; reflexivity) d Hd) as H.
  cbn beta in H. apply Z.leb_le in H. exact H.
Qed.
Lemma base_dist_le_big : forall q, 2 <= q < 256 -> arr_get base_dist_a (arr_get dist_code_a (256 + q)) <= 128 * q.
Proof using .
  intros q Hq.
  pose proof (forallb_seq_spec (fun q => (q <? 2) || (arr_get base_dist_a (arr_get dist_code_a (256 + q)) <=? 128 * q)) 256
                ltac:(vm_compute; reflexivity) q ltac:(lia)) as H.
  cbn beta in H. apply orb_prop in H. destruct H as [H|H]; [apply Z.ltb_lt in H; lia | apply Z.leb_le in H; exact H].
Qed.
Lemma base_dist_le : forall d, 0 <= d < 32768 -> 0 <= d - arr_get base_dist_a (d_code d) < 2 ^ 15.
Proof using .
  intros d Hd. pose proof (base_dist_bound (d_code d)) as B. unfold d_code in *.
  destruct (Z.ltb_spec d 256) as [C|C].
  - pose proof (base_dist_le_small d ltac:(lia)). lia.
  - rewrite Z.shiftr_div_pow2 in * by lia.
    assert (Hq : 2 <= d / 2 ^ 7 < 256) by (split; [apply Z.div_le_lower_bound; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (base_dist_le_big (d / 2 ^ 7) Hq).
    pose proof (Z.mul_div_le d (2 ^ 7) ltac:(lia)). change (2 ^ 7) with 128 in *. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac tab_range :=
  lazymatch goal with
  | |- 0 <= wb _ _ < _ => apply wb_range
  | |- 0 <= pb _ _ < _ => apply pb_range
  | |- 0 <= arr_get length_code_a _ < _ => apply length_code_bound
  | |- 0 <= arr_get dist_code_a _ < _ => apply dist_code_bound
  | |- 0 <= arr_get extra_lbits_a _ < _ => apply extra_lbits_bound
  | |- 0 <= arr_get base_length_a _ < _ => apply base_length_bound
  | |- 0 <= arr_get extra_dbits_a _ < _ => apply extra_dbits_bound
  | |- 0 <= arr_get base_dist_a _ < _ => apply base_dist_bound
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
End FXG.
Ltac tab_bound :=
  lazymatch goal with
  | |- 0 <= arr_get ?tt ?i < _ =>
      first [ pose proof (length_code_bound i) | pose proof (dist_code_bound i)
            | pose proof (extra_lbits_bound i) | pose proof (base_length_bound i)
            | pose proof (extra_dbits_bound i) | pose proof (base_dist_bound i) ];
      lazymatch goal with H : 0 <= arr_get tt i < _ |- _ => lia end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
End FXG.
Ltac cb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      lazymatch v with
      | pb ?tt ?i =>
          match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
            eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
      | wb ?d ?i =>
          match goal with H : cells sg m ?P 1 1%nat ?len (arr_get d) |- _ =>
            eapply (wb_read1m sg m P len d i a H); [lia | lia] end
      | arr_get length_code_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get length_code_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get length_code_a) i a _ H); [lia | tab_bound | lia | reflexivity] end
      | arr_get dist_code_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get dist_code_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get dist_code_a) i a _ H); [lia | tab_bound | lia | reflexivity] end
      | arr_get ?tt ?i =>
          match goal with H : cells sg m ?P 4 4%nat _ (arr_get tt) |- _ =>
            eapply (u32_read_at sg m P _ (arr_get tt) i a _ H); [lia | tab_bound | lia | reflexivity] end
      end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record CBHu (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (LT DT : Z) (lfc ldl dfc ddl : arr) : Prop := {
  cbh_ret : ret_ok ra;
  cbh_L : BRH F S p PBL;
  cbh_fr : call_frame F mem S (p_pending_buf p) PBL sp 96;
  cbh_br : BR6u F mem0 S p PBL mem ds;
  cbh_rod : trees_rod_clear6u mem;
  cbh_ok : compress_block_ok PBL ds lfc ldl dfc ddl;
  (* [comment removed for export] *)
  cbh_T : forall m s', BR6u F mem0 S p PBL m s' ->
    (forall t, tree_fc s' t = tree_fc ds t) -> (forall t, tree_dl s' t = tree_dl ds t) -> trees_rod_clear6u m ->
    cells s6u_segs m LT 4 2 286 (arr_get lfc) /\ cells s6u_segs m (LT + 2) 4 2 286 (arr_get ldl)
    /\ cells s6u_segs m DT 4 2 30 (arr_get dfc) /\ cells s6u_segs m (DT + 2) 4 2 30 (arr_get ddl);
  cbh_LT : 0 <= LT /\ LT + 1144 <= 2 ^ 63;
  cbh_DT : 0 <= DT /\ DT + 120 <= 2 ^ 63;
  (* [comment removed for export] *)
  cbh_sn : 0 <= ds_sym_next ds /\ ds_sym_next ds + 3 < 2 ^ 31;
  cbh_LB : 0 <= ds_lit_bufsize ds < 2 ^ 32;
  cbh_PBL : 0 < PBL;
  (* [comment removed for export] *)
  cbh_al : S mod 8 = 0;
  cbh_pb0 : 0 < p_pending_buf p;
  cbh_lt0 : 0 < LT /\ LT mod 2 = 0;
  cbh_dt0 : 0 < DT /\ DT mod 2 = 0;
  cbh_lfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15;
  cbh_dfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 }.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 96).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis HH : CBHu F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl.

Let Hret : ret_ok ra := cbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := cbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 96 := cbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := cbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := cbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hok : compress_block_ok PBL ds lfc ldl dfc ddl := cbh_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := cbh_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := cbh_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := cbh_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := cbh_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := cbh_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := cbh_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := cbh_al _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPB0 : 0 < PB := cbh_pb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT0 : 0 < LT /\ LT mod 2 = 0 := cbh_lt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT0 : 0 < DT /\ DT mod 2 = 0 := cbh_dt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15 := cbh_lfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 := cbh_dfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 96 <= sp <= 2 ^ 63 := proj1 Hcf.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition PURE (s : deflate_state) : Prop :=
  PBB s /\ BINV PBL s
  /\ (forall t, tree_fc s t = tree_fc ds t) /\ (forall t, tree_dl s t = tree_dl ds t)
  /\ ds_lit_bufsize s = LB /\ ds_sym_next s = sn /\ arr_len (ds_pending_buf s) = PBL.

(* [comment removed for export] *)
Definition GI : franges := [(S, 5968); (PB, PBL)].

Definition CI (m0 m : word -> option byte) (s : deflate_state) : Prop :=
  BRm m s /\ trees_rod_clear6u m /\ PURE s /\ agree_out GI m0 m.

(* [comment removed for export] *)
Lemma PURE_send : forall s v l, PURE s -> 0 <= l <= 16 -> sb_room PBL s l -> PURE (send_bits s v l).
Proof using HDT HDT0 HLBr HLT HLT0 Hsn Hsp.
  intros s v l (P1 & P2 & P3 & P4 & P5 & P6 & P7) Hl Hr. unfold PURE.
  split.
  { unfold PBB in *. unfold send_bits, put_short, put_byte. destruct (Buf_size - l <? ds_bi_valid s); dsred; [|exact P1].
    rewrite !arr_len_set. intros i Hi. rewrite !arr_get_set.
    destruct (_ && _); [apply wrap8_range|]. destruct (_ && _); [apply wrap8_range|]. apply P1. exact Hi. }
  split; [apply send_bits_BINV; assumption|].
  split; [intros t; rewrite sb_tree_fc; apply P3|]. split; [intros t; rewrite sb_tree_dl; apply P4|].
  pose proof (sb_pbl s v l) as E. rewrite send_bits_shape in E |- *. cbn [upd4] in E |- *. dsred. rewrite E. tauto.
Qed.

(* [comment removed for export] *)
Definition KREGS (R : bvmap 5 word) : Prop :=
  getr R 10 = zw S /\ getr R 13 = zw (S + 5888) /\ getr R 11 = zw LT /\ getr R 12 = zw DT
  /\ getr R 15 = zw 1 /\ getr R 16 = zw 16 /\ getr R 17 = zw 31 /\ getr R 28 = zw 65535
  /\ getr R 29 = zw AddrU.d__length_code /\ getr R 30 = zw (addr! (2 ^ 64 - 1 - AddrU.d__length_code)) /\ getr R 5 = zw 18446744073709551596
  /\ getr R 6 = zw 256 /\ getr R 7 = zw 4 /\ getr R 31 = zw 32768 /\ getr R 2 = zw SP.
Definition KP : list (Z * expr) :=
  [(10, EVar 32); (13, EAdd (EVar 32) (ELit 5888)); (11, EVar 37); (12, EVar 38);
   (15, ELit 1); (16, ELit 16); (17, ELit 31); (28, ELit 65535); (29, ELit AddrU.d__length_code); (30, ELit (addr! (2 ^ 64 - 1 - AddrU.d__length_code)));
   (5, ELit 18446744073709551596); (6, ELit 256); (7, ELit 4); (31, ELit 32768); (2, EVar 44)].

(* [comment removed for export] *)
Definition RBr (r : reg) (R : bvmap 5 word) (s : deflate_state) : Prop :=
  (bv_unsigned (getr R r)) mod 2 ^ 16 = ds_bi_buf s.

Definition CLOB : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition CLOBI : list reg := [5; 6; 7; 8; 9; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition cbF (A : arr) (f : nat) (x : Z) : Z :=
  match f with
  | 0%nat => wb A x
  | 1%nat => pb lfc x | 2%nat => pb ldl x | 3%nat => pb dfc x | 4%nat => pb ddl x
  | 5%nat => arr_get length_code_a x | 6%nat => arr_get dist_code_a x
  | 7%nat => arr_get extra_lbits_a x | 8%nat => arr_get base_length_a x
  | 9%nat => arr_get extra_dbits_a x | _ => arr_get base_dist_a x
  end.

Definition FBc : list (nat * Z) :=
  [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 65536); (4%nat, 65536);
   (5%nat, 29); (6%nat, 30); (7%nat, 6); (8%nat, 259); (9%nat, 14); (10%nat, 24577)].

Definition cbC : cfg :=
  CFG FBc [] [EVar 1%nat]
      [(addr! (AddrU.f_compress_block + 0xac)); (addr! (AddrU.f_compress_block + 0x118)); (addr! (AddrU.f_compress_block + 0x218)); (addr! (AddrU.f_compress_block + 0x344)); (addr! (AddrU.f_compress_block + 0x46c)); (addr! (AddrU.f_compress_block + 0x4a0)); (addr! (AddrU.f_compress_block + 0x5cc)); (addr! (AddrU.f_compress_block + 0xa0)); (addr! (AddrU.f_compress_block + 0x6ec))] [].

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 17);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 256); (40%nat, 32768); (41%nat, 2 ^ 31 - 3);
   (42%nat, 2 ^ 31); (43%nat, 30); (44%nat, 2 ^ 63); (45%nat, 2 ^ 64); (46%nat, 512); (47%nat, 65536);
   (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64);
   (54%nat, 2 ^ 64); (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64); (58%nat, 2 ^ 64)].

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [cbF].

(* [comment removed for export] *)
Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].

(* [comment removed for export] *)
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  rewrite ?srlw_not_zero by lia; rewrite ?srlw_not_zero_mod by lia;
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close
        | umod ].

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; cb_read
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | nf; zc
            | intros; nf; tab_range ].

(* [comment removed for export] *)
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
Local Ltac ob_fbq := intros; nf; tab_range.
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
Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs cbC fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs cbC fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs cbC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HRC HP :=
  let P1 := fresh "Ppb" in let P2 := fresh "Pbinv" in let P3 := fresh "Pfc" in let P4 := fresh "Pdl" in
  let P5 := fresh "PLB" in let P6 := fresh "Psn" in let P7 := fresh "Plen" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5 & P6 & P7); unfold PBB in P1;
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P2 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let Csn := fresh "Csn" in let Csb := fresh "Csb" in
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn; pose proof (dsl_sym_buf _ _ _ _ _ _ _ _ Hsc) as Csb;
  dsred in Csn; dsred in Csb; try rewrite P6 in Csn; try rewrite P5 in Csb; clear Hsc;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5936; dsred in C5940; dsred in Cpb;
  let TL1 := fresh "TL1" in let TL2 := fresh "TL2" in let TD1 := fresh "TD1" in let TD2 := fresh "TD2" in
  destruct (HT _ _ HB P3 P4 HRC) as (TL1 & TL2 & TD1 & TD2);
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let HLT' := fresh "HLT'" in pose proof HLT as HLT';
  let HDT' := fresh "HDT'" in pose proof HDT as HDT';
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cells R6u _ _ trod_ok6u HRC) as Tlc; pose proof (dist_code_cells R6u _ _ trod_ok6u HRC) as Tdc;
  pose proof (extra_lbits_cells R6u _ _ trod_ok6u HRC) as Txl; pose proof (base_length_cells R6u _ _ trod_ok6u HRC) as Tbl;
  pose proof (extra_dbits_cells R6u _ _ trod_ok6u HRC) as Txd; pose proof (base_dist_cells R6u _ _ trod_ok6u HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6u] in Tlc, Tdc, Txl, Tbl, Txd, Tbd.

(* [comment removed for export] *)
Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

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
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq64'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq64'; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HRC HP HAG MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [pure_fin HP | ag_tower HAG] ] ]
                 | tregs ]
      end
  end.



(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac Fs n := lazymatch n with O => constr:(@nil bool) | S ?k => let r := Fs k in constr:(false :: r) end.

Lemma lit_site : forall regs m0 m s sx lc,
  CI m0 m s -> 0 <= lc < 256 -> 0 <= sx /\ sx + 3 < 2 ^ 31 ->
  sb_room PBL s (arr_get ldl lc) -> 0 <= arr_get ldl lc <= 15 ->
  KREGS regs -> getr regs 14 = zw sx -> getr regs 18 = zw lc ->
  let s2 := send_bits s (arr_get lfc lc) (arr_get ldl lc) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_compress_block + 0x218)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_compress_block + 0xa0)) : word) m' s6u_rom)
    /\ CI m0 m' s2
    /\ (KREGS R /\ getr R 14 = zw sx
        /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)).
Proof using HDT HDT0 HLBr HLT HLT0 HLb HPB0 HPBL HT Hlfc15 Hsn Hsp.
  intros regs m0 m s sx lc (HB & HRC & HP & HAG) Hlc Hsx Hroom Vdl HK P14 P18. cbv zeta.
  open_br HB HRC HP.
  destruct HK as (P10 & P13 & P11 & P12 & P15 & P16 & P17 & P28 & P29 & P30 & P5 & P6 & P7 & P31 & P2).
  assert (Edl : pb ldl lc = arr_get ldl lc) by (apply pb_small; lia).
  pose proof (Hlfc15 lc ltac:(lia)) as Vfc.
  assert (Efc : pb lfc lc = arr_get lfc lc) by (apply pb_small; lia).
  pose proof HLT0 as (HLTa & HLTb). pose proof HPB0 as HPB0'.
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ldl lc) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run_open 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
        [RVal (EApp1 2 (EVar 39)); RVal (EVar 36); RVal (EApp1 1 (EVar 39)); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33)]
        (KP ++ [(14, EVar 41); (18, EVar 39)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; lc; 0; sx; sn; 0; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]).
  - run_open 120%nat [false; false; false; false; true; false]
        [RVal (EApp1 2 (EVar 39)); RVal (EVar 36); RVal (EApp1 1 (EVar 39)); RVal (EVar 47)]
        (KP ++ [(14, EVar 41); (18, EVar 39)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; lc; 0; sx; sn; 0; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]).
Qed.



(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lt_blk : forall regs m0 m s sx,
  CI m0 m s -> 0 <= sx /\ sx + 3 < 2 ^ 31 ->
  KREGS regs -> getr regs 14 = zw sx ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_compress_block + 0xa0)) : word) m s6u_rom)
           (mkst R (if sx + 3 <? sn then ((waddr! (AddrU.f_compress_block + 0xac)) : word) else ((waddr! (AddrU.f_compress_block + 0x6ec)) : word)) m s6u_rom)
    /\ KREGS R /\ getr R 14 = zw (sx + 3)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HDT HLBr HLT HLb HPB0 HPBL HT Hsn Hsp.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6u_1 ()) [] "#-u:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cg005lf3f2f1O3g007DS1Dg007_S1Eg008`S1Fg009lS1G!tm11!u&71!s/11!u<+HO1S1IO1!s$/S1JO1S1K!s<3LQ!t:61Q!sO5MQ!tc91Q1J!sR1O1S1Np,1Fp,4mem0p,1Sp,1pp,3PBLf3f2O;Q!up$:JS1Of3O1!s5%;cS1Pf2O1g00==S1Qg00>DS1Rf4f3O3O2O2!sO%?\S1Sg00@8S1Tf2O2g00@VS1Ug00A2S1Vf2!t|$!v1,W!sJ$AOS1X!u>'!s@&Y!sP'!s%+!s?&ZO1S1[O1S1\O1S1]O2S1^O!t;%AlS1_f7!tx$CGS1`!y'%CaS1af8g00DbS1bQ15!t;'!ss$cO1S1dg00EES1eO3S1f!st$EaS1gf4O!y,%FeS1hQ1>!s%$Dg00G?S1iQ!y1$HBS1jp,2fxf:Q1bQ1<!w\-!y;51!s%1!s;%!{v$kO1S1l!w~5m!s51nQ!tv%o!uK$ICS1pO5Q!tQ'0g00JNS1q!ut%JnS1rQ1Vf6Q1WO2S1sg00KKS1tp,2dsO1O2!u&4!tv+!tG2u!tG&v!sX=!s+8!s/%k!uM1!s$3S1w!t,&xn010!s#$20000f8Q1pO5O3Q1DQ1_f0!zX$Q!xM$Q1af0Q1fO2S1yQ1gQ1sO1O3!~a$5O1S1z!sN$qg00LgS1{!v<$MnS1|!xR$OIS1}O3S1~!su,2f1O2S20Q1af<f1O2O3!#3C$i201rpB1120O2O2O2i211RpB0121O2!sJ%!s+/f0Q1EQ1FQ1LQ1MQ!}4?5f4!}4$Q1Of6!uU&Pf5O1Q1QQ1Rf7f6!|x+Q1Of7!sJ+6!sJ+8f7O3!sH&SQ1Tf6O2Q1UQ1sQ!|0%Q1_f;O1!u`,<!vW$Q1gf8!vS%!{G,Q!{B$!yj+>Q1of<Q!y~1Q!yy$Q!yt%:!yt%21Q!yo0vQ!x<4<!x<?!x2$21!t]%zQ!w^+!wU%@!wU/!wP/!wKAOf9!vN+9!vN+;f:!vN+Pf:!s>+<f;!tk&!vd$:!vd%21!vd-?!vd/@!z=%2!vg$<!vgBBQ1of@!vg?>!vg&3!vgD@!vgE3!vg:D!vgYPf<!vE+?f>!vE/=!z'&Vf=!u7$!vL-B!vL/C!z2+?O1O3f4Q1PfA!#9b&OiS24!sW%Dg00Q>S25!|1&B!#9]&RPS26Q1`g00SjS27g00U8S28fCf0O2Q28!vT$f0O2S29O3i221t!uY$!xY$!sa$Q!s\$VPS2:!s\':!s\-;!v8$!sW&1`Q1Cg00WhS2<!ti$2<!w^'3!sG+Q1t!u,%t!sB-!s`&YGS2=!s1%ZYS2>fBO1O2!uM%!~4%!s$%!yM>GQ1ofE!yM?C!yM&?!yMDE!yME?!yM:I!yMCf0Q24fD!sy%!x%+EO!wA0Q28fF!w<%9!w0/!sF,:!sF'!wP5Q2<fE!wK>E!wK7Q!wF$Q2>fE!wA;!t}-F!t}5G!t}BG!t}?F!t}>F!t}AF!t}7!y>>KQ1ofI!y>?G!y>&@!y>DI!y>E@!y>:M!y>G!w5'H!w55J!w5BJ!w5?I!w5>I!w5AI!w59!tk1K!tkBK!tk?J!tk>J!tkAJ!tk5!xx>OQ1ofM!xx?K!xx&A!xxDM!xxEA!xx:Q!xxG!v{-M!v{BN!v{?M!v{>M!v{AM!v{7!tI1O!tI?N!tI>N!tIAN!tI3!xD>SQ1ofQ!xD?O!xD&B!xDDQ!xDEB!xD:U!xDP:fQ!vY?Q!vY>Q!vYAQ!vY5!t#-R!t#>R!t#AR!t#1!wX>WQ1ofU!wX?S!wX&C!wXDU!wXEC!wX:Y!wXF!v7+T!v7>U!v7AU!v73!sa-V!saAV!sa/!vp>[Q1ofY!vp?W!vp&D!vpDY!vpED!vp:]!vpL1tfX!uqAY!uq/fA!#;B+Z!va&!#Gl%g00\8S2Ef[!uH%SQ!s2%Q1GQ19O1S2F!{L+!sY,]TS2G!sY'UQ!s2%Q1XQ1YQ2FO2S2H!s\+!sY&^nS2I!t4-!s2$!to&!#9PB`Q1of^!wf?\!wf&J!wfD^!wfEJ!wf:b!wfG!uh&Q2Ef]!vq-]O1Q!vi5Q2Gf^!vd-^O1Q!vY2Q2I!sI'S!s2&!vT1!st1_!st-_!st9_!st-_!st/!wH>dQ1ofb!wH?`!wH&K!wHDb!wHEK!wH:f!wHPGfa!v+-a!v+9b!v+-b!v+/p,3HLbg00`I!#Y<$!#Y5-O4!w?/p,1SO2S2L!s5$Vp,1Sg00aKS2MO2S2N!|$&!#b>%\O1S2OO1S2PO2S2QO2O2S2R!sw/g00bSS2!t?$O1O2S2T!t%%Q!s:'!tv'S2UQ!si'V!#Qd$c`S2W!uH$N!sU+!uY&U!tx%O2S2X!sS%d:S2Yp,1F!u-&!#_G&!#aI$2S2Z!s8$8O1S2[!wz%!sV8!#bI1!s2/4O1S2\O1O1S2]O1S2^!#_d%2_!#_q'2S2`Q1Y!t/A1Q!sX1a!sB$7O1S2bO3!s]'!v@2!#B9%S2cO2S2dO2S2e!{O>iQ1ofg!{O?e!{O&f!{ODg!{OEf!{O:k!#@}FRQ2e!vN$VQ2d!uJ>mQ1ofk!uJ?i!uJ&g!uJDk!uJEg!uJ:o!uJG!uA%DQ2XQ2c!uJ>qQ1ofo!uJ?m!uJ&h!uJDo!uJEh!uJ:s!uJGXQ2cg00eC!#epHqfpfkO<!}V%fHS2i!s^/fq!sU'fpO8!sK%gSS2jQ1F!sB%fpO4!s>%h]S2kfpO!#]r%j4S2l!sM'p!sM&Q1Q!tY-fq!u}$g00k=S2m!sw%Q2M!}O&mfq!|n4!#lb$lAS2n!v9$A!sq'0O1g00lZS2oQ1@O1S2pO3O1S2qQ!sQ'!v^$1Q!s?%!vc%i231x!vh$!#X{,O!#M3&!v%1r!v%+q!v%$Q!u|%!s=$fq!uU%2kfq!x?%!ur%r!sV&!ur6r!u\+r!um3r!um7Q!u@/t!u@4!u;5!{6>vQ1oft!{6?r!{6&r!{6Dt!{6Er!{6:x!{6G!wK1t!wK+s!wK/u!wK$t!wK+t!wK/u!sV$t!wK7u!w:+u!wK3u!wKDw!wKH!tq'v!tq$u!tq+u!tq/v!tq$u!tq7v!t`+v!tq3v!tqDx!tqD!y<>zQ1ofx!y<?v!y<&s!y<Dx!y<Es!y<:|!y<G!w%$x!w%$w!w%+x!w%/y!w%$x!w%7y!vp+y!w%3y!w%D{!w%F!t\$y!t\/z!t\$y!t\7z!tK+z!t\3z!t\D|!t\B!x]>~Q1of|!x]?z!x]&t!x]D|!x]Et!x]9p+01A!x`Gkf{!vo/}!vo$|!vo7}!v^+}!vo3}!voCp+01@!vrD!tS'~!tS$}!tS7~!tB+~!tS3~!tSGA!tS@!xE=p+01CQ1o!sj$!xK?~!xK&u!xKC!sp,!xN@u!xN=E!xNGlQ1F!t9$p,1p!wM$!vu6p+01B!vg'!s3$!v{2!s:$!v~GD!v~B!tG6C!t3/C!tG6C!tGGE!tG>!xEAG!xE&!#v6>!xm&!xH$v!xHG!#v<Ev!xH=!#v?F!vf4E!vR/F!vf6F!vfGH!vf@!sq'G!t,6G!t,GI!t,<!wkAK!wk&I!wkB!#tf&w!wkG!#tiEw!wk=!#tlG!v8$I!vL6J!vLGL!vL>!so'K!soGM!so:!w;AO!w;&M!w;B!#s%&x!w;G!#s+Ex!w;=Q!w;LM!v6GP!v6:g00m<!#O`/+01O!#G[&p+01NfIO9g00nHS2y!#6b%O!#XM6!#YP'2^O1S2zO1S2{!$:,,2|O2S2}g00oJS2~Q!s%'g00oiS30!sK$3!s'$2O1S33Q1t!tO$O1O5g010H!tv3P!tv/OfJO9Q!tq+P!#[I9!ta034O2S35Q!t\-Q33O1S36O1S37O1S38O1S39!#]t-Q2<!t?$O1O2!th$1SS3:!#ip$!tI$O1Q1C!tY,RQ2}Q33f0O5i241z!x0$4f!#j@,ffO6!sV,Q!sV%!yz-5Q!t-%!tG%Q!t-2SQ35Q!tq1f0O2O5!t7+!#oC'fk!t7/R!s_5!#on,!uR&o!#UnG!tV$!sz$p+01MO<!}n$!tp,2ZQ39Q2I!sI$!uH$!sF1!ws&2FO2S3;!sR$!t`&!sQ42`Q31Q2G!sq;2aQ33Q2E!sF+g0136S3<!sH,!uc'1GQ13O1!xe$0!|N'g0149S3!#nj%!sl'2O7O!#CF-!t>'T!uQ0S!t^4TQ!uE@T!uE0!se7!uE/!sF%!u@+T!u@BQ!u;/S!u;/!#5e@X!#5e%V!#5eAT!#5e$3>!#5eFV!#5eC3>!#5e<Z!#5eF!vS'V!wZ0U!vs4W!wZAW!wZ0V!sF7!wZ-V!wZ1W!wZOV!wZ1!t2-X!tqAX!tq0W!sF7!tq-W!tq1X!tqOW!tq,!yKA\!yK&Z!yKBX!yK&?!yKGZ!yKE?!yK=^!yKOZ!w8A[!w80Z!sF7!w8-Z!w81[!w8OZ!w8/!t0-\!tP0[!tP4\!tP0[!tP1\!tPO[!tP'!x`A`!x`&^!x`B!#{E%3@!x`G!#{HD3@!x`=b!x`O^!vo0]!vo4_!vo0^!vo1_!voO^!vo,!t--`!t-0_!t-1`!t-O_!t-%!wuAd!wu&b!wuB!#{r%3A!wuG!#{uD3A!wu=f!wuOb!vM0a!vM1c!vMOb!vM%p,2HT!v8$!sh$!wo$p+0!sw%Bp!}A$6Q1D!t4,dp,2LTQ2bQ31!#E/&!$\i-8O1S3B!#E5+CO1S3D!tJ%p,3lfcO2S3EO7!s|1Q1V!t#%1YO2S3F!t/&!s`/dlO2S3G!s`3p,2D!t^2[O1S3HO1S3I!se+d!tG%JO7!tD4D!tD'K!tD'!s]-!tD%L!#:@-!sf+e!v&/3DQ!uM4eQ!u@0!u23e!u2/3IQ!tl1eQ!t_0L!#9xFi!{G&g!{GB!#{j%3M!{GG!#{mD3M!{G=!#{pF!uj+g!vpCh!vpAh!vp@h!vp:!sg-i!t-Ai!t-@i!t-6!wvAm!wv&k!wvB!#~>%3N!wvG!#~AD3N!wv=o!wvOk!vMAl!vM@l!vM8!se-m!se@m!se4!w2@21!w2&o!w2B!$#~%3O!w2G!$$%D3O!w2<23!w2Oo!v+?20!v+4p,3Hsp!t]$!$1|4HO1S3P!#7K&QO1S3Rp,2spO2S3SQ1S!s3$Q2QO2S3T!$6'%T!ss'T!}]$O2S3U!$5h&2LT!t3,3C!t$'VO2!sk&W!sk%D!sk0D!sk$X!sk+D!sk/H!sk'Y!sk+ZO2g015Kg016\S3[!us&4g017gS3\p+01j!#;[,!s@$98Q3[!#;\4!v2-;!t6%]O1S3^!#8J$g01:FO2O7g01;dQ!t9+5Q!t4%k!t4/5g01=3!t4?!t&%_O1S3`!t/+>?!t/&?[!t/,6!t/&l!t//6g01@l!t/%2bQ33!s}$1Q1c!u0%a!sz+B:!sz&CX!sz,7!sz&m!sz/7g01Di!sz/!sm-F7!sm&GU!sm,8!sm&n!sm/8g01Hf!sm0I!sm+J4!sm&KR!sm,9!sm&o!sm/9g01La!sm:Mm!#Cb$!|h+!|L$<Q!$vx+kO1S3b!$rK$3cO2Q1gp,1S!}1%!s]=IO1S3d!s]&e!s]$Q35O1S3f!s_@2\O1S3g!s_&h!t>&2LT!t?B3PO1S3i!s^&j!s^'D!s^C!#@a$k!s^&l!tw%!z$&O1S3m!sd=2F!s\&n!s\%2FO1S3o!tuABO1S3p!s_&q!t=&!{%$r!tvA2!zQ+s!sd&t!t{,1!s%?2O!#Dc&!s$/S3uO1S3vO1S3w!tI=3a!t<&x!t<,!#Eo1!#ez'!$y911!$?H$3y!tM7!tU,zO1S3{!tP>I!tP&|!uf0!#6r-1!tM11!tV4!u$2!s%s3u!uW?}!sC=!s$,S3~O!sMG40O1S4!{:B4O1S42!vU%43!x#0!v1R!tdK!t@$5!tdAHO1S46!td&7!~q&^O1S48!s_AZO1S49!s_&:!|{&bO1S4;!s_>]!sW&<!uv3!s%-3_!u=1=O1S4>O1S4?O3!s}9Y!s}&@!s}$g01OIS4A!#=k$3RO2S4BO1S4CO!$<s1!s$/!#B,@>!#B,$2<!#B,@2!$}\%4D!#B,E2!$}_D4D!#B,<!$}bD!#Gq$!vO->Q!#8|A?Q3eO2Q!#8^6?Q!#8HB?Q!#82B?Q3lO2Q!#7g6?Q3nO2Q!#7Q6?Q3qO2Q!#736?Q3tO2Q!#6'6?Q3xO2Q!#4t6?Q3|O2Q!}h7?Q!}R$!|E7?Q!|/$!|#7?Q!{i$!{a7?Q!{S$!zz4?Q!zl$!zRC!ss1@!we=@!weD@!weD@!we=@!we=@!we=@!we=@!we=@!we=@!we=@!we=@!we=@!we:@!weE!#37@B!#37%@!#37A!%-+%4E!#37F!%-/D4E!#37<D!$0JF!uz-B!z+=C!z+DC!z+DC!z+=C!z+=C!z+=C!z+=C!z+=C!z+=C!z+=C!z+=C!z+=C!z+:C!z+G!sq1D!wHDD!wHDD!wH=D!wH=D!wH=D!wH=D!wH=D!wH=D!wH=D!wH=D!wH=D!wH:D!wHC!~LAF!~L&D!~LBB!~L&F!~LGD!~LEF!~L=H!~LRF!ygDG!ygDG!yg=G!yg=G!yg=G!yg=G!yg=G!yg=G!yg=G!yg=G!yg=G!yg:G!ygE!so1H!v|DH!v|=H!v|=H!v|=H!v|=H!v|=H!v|=H!v|=H!v|=H!v|=H!v|:H!v|A!}cAJ!}c&H!}cBF!}c&G!}cGH!}cEG!}c=L!}cRJ!yCDK!yC=K!yC=K!yC=K!yC=K!yC=K!yC=K!yC=K!yC=K!yC=K!yC:K!yCC!sm1L!vX=L!vX=L!vX=L!vX=L!vX=L!vX=L!vX=L!vX=L!vX=L!vX:L!vX?!|sAN!|s&L!|sBJ!|s&H!|sGL!|sEH!|s=P!|sRN!xw=O!xw=O!xw=O!xw=O!xw=O!xw=O!xw=O!xw=O!xw=O!xw:O!xwA!sk1P!v;=P!v;=P!v;=P!v;=P!v;=P!v;=P!v;=P!v;=P!v;:P!v;=!|2AR!|2&P!|2BN!|2&I!|2GP!|2EI!|2=T!|2RR!xZ=S!xZ=S!xZ=S!xZ=S!xZ=S!xZ=S!xZ=S!xZ=S!xZ:S!xZ?!si1T!uv=T!uv=T!uv=T!uv=T!uv=T!uv=T!uv=T!uv:T!uv;!{PAV!{P&T!{PBR!{P&J!{PGT!{PEJ!{P=X!{PRV!x==W!x==W!x==W!x==W!x==W!x==W!x==W!x=:W!x==!sg1X!uY=X!uY=X!uY=X!uY=X!uY=X!uY=X!uY:X!uY9!znAZ!zn&X!znBV!zn&K!znGX!znEK!zn=\!znRZ!wx=[!wx=[!wx=[!wx=[!wx=[!wx=[!wx:[!wx;!se1\!u<=\!u<=\!u<=\!u<=\!u<=\!u<:\!u<7!z4A^!z4&\!z4BZ!z4&L!z4G\!z4EL!z4=`!z4R^!w[=_!w[=_!w[=_!w[=_!w[=_!w[:_!w[9!sc1`!tw=`!tw=`!tw=`!tw=`!tw:`!tw5!yRAb!yR&`!yRB^!yR&!$FJF!ss&!yR@!$FJ<2d!yRRb!w>=c!w>=c!w>=c!w>=c!w>:c!w>7!sa1d!tZ=d!tZ=d!tZ=d!tZ:d!tZ3!xpAf!xp&d!xpBb!xp&!$GDF!ss&!xp@!$GD<2h!xpRf!vy=g!vy=g!vy=g!vy:g!vy5!s_1h!t==h!t==h!t=:h!t=1!x6Aj!x6&h!x6Bf!x6&!$HHF!ss&!x6@!$HH=l!x6Rj!v\=k!v\=k!v\:k!v\3!s]1l!sx=l!sx:l!sx/!wTAn!wT&l!wTBj!wT&P!wTGl!wTEP!wT<30!wTRn!v?=o!v?:o!v?1!s[030!s[930!s[,!vr@32!vr%30!vrBn!vr&Q!vrF!ss&!vr@Q!vr=4!vrQ32!uz:3!uz,p,3Hsn!tS$SQ1T!u:/S4R!&0z$!s;,!ua$Q1^O2S4SO2g01Of!u}%3!sB%S4!si0g01PHS4UQ1UQ!s@1!t=$!s}+4TO2Q1r!sJ2O3!w++32!tI&!sh/qQ!t$%!sH%3!tO&V!t5>V!|WB3:!xc&8!xc8f!xF<8!xFD!ts%!&AT$!xP=<!xPD1!uh,4!uh&W!w93lS4Xg01QMS4Yg01RUS4Z!$NR$37g01S[S4[p+039g01T_S4\!$NQ$U<S4]Q!%<r%!s0$!$hM+!s5&I!u;$!s6,!%&5&!s6'E!sF0!$VA$!s1'D!s1&Q1!s/3p+035!s:'t!sy1!sS+4B!se;Q1Tg01U\S4^Q1CO1O3!s$,S4_!s5/!s$'g01V<S4`!s0$WCS4a!$jc$36O1O1g01X\S4bO4S4cO3S4dg01Y`g01ZhS4e!%0#/!s%_39O1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~Q2|Q33Q!uGD!sU$50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O4S5;Q4]Q!zE$\0S5<Q1}g01]8S5=g01]jS5>Q4eQ!s\%?g01_2S5@Q!$}7$S5AQ!sl%BQ4^Q4YO1O3S5Cg01`:!{7'!%2u2!s0,p+01Vg01aDS5D!yr11C!}0$!s9-f0O3!|s$4g01abS5E!$n{+Q!$^R%!$mk%5F!%l`&1bSS5G!sO,O!&@`/g01c3S5HQ1YQ2PO!&@H$!sj'I!sx&!s?-2Q!sf1Q5Fg01c[S5Jg01d7S5K!sq%f1!tz$000i252Ha!u-$5Q5FQ5J!s}'!sr/!sC$E!%3Q$[O2Q!%o[%T!s4%!s1%5G!sF+!tT3H!%oo&:O1S5LO2Q!u4+!s4$!uM&XQ1Y!s7$S5M!u?4Q5JQ!u5%5L!u5,!u/6!sb0!sC$!tM%]!tE/!s4$!tE&^!t:>1]!t:@!sb0!vC'!$sB&Q3XQ!xX'!v<$!s?'!t>21ei267__sat16pB2126i27!s7&7!s7$7i28!s7&8!s7$8i29!s7&9!s7$9i2:!s7%20!s7$:i2;!s7&1!s7$;i2<!s7&2!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>S5N!uc$CQ4^g01d[S5OO1g01eGS5PQ!s3'gS5QQ1Cf!}$$Rg01fES5SQ1C!sE$fcS5Tg01gGS5U!s;'h2S5Vg01hQS5WQ5Wg01i1S5Xg01iQS5Y!#9G$j<S5Z!|t$3O2S5[g01j_Q5[O4g01kFS5\O7g01kfQ!t$&Q5XO2S5]g01lHf0f2g01m:S5^Q1qg01mTS5_O2S5`!}t$qg01n4f0f2O2Q5_O3dg01n!~5%Tf1O3O4S5ai2?4__ff!v1$?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1!yE$B!#3/'f0!#3#$112Bf0!#<_,1i2C7__arith!sh$Ci2D;liafast_de!t4%DQ5!$0o,!|:%g01o?Q2[g01o\Q33O1O2O2S5bO2g020<!sV-5bQ!x9-!x#$Q!x/&Q5RQ!ws+20_S5c!vl,VQ!wd$Q5Xg021CS5d!sB7Q5T!s=9!x5%21gS5e!vt%O2S5fg022JS5g!x8$Q5\O7S5h!skC31S5iQ1CQ5[Q!st&WO2O3g023TS5jg024;S5k!sI$!sF%YO2S5lQ10Q1\O!x=$!t;&mO7Q2oQ5WO1Q!uI;!t_A!tT$jQ!t=&!t2%:!t20nO7O8Q5]Q5a!yP%!yD%!y;%!y3-!#G_%f0O2S5o!&QS%0!#GO,5p!#Kc%!sM$!|r$qQ1Uf1Q5M!#3S/!yp2!#Hh$O!~K%C!y\%O3O6O8Q1hQ5P!%qV$5rQ5r!#EB&?Q5r!xu$4^!#;d%8!#EQ$g025^S5sQ!#C~$:Q4\!ya$!#CtF7!#CtA7!#CtV6Q!#Bv8Q4`O3Q!#Bl'7O1O1Q4bO4S5tQ4~O2Q2|O2O1Q33O4g026bS5uQ5rf0!#JM$`!z'%7Df0O1Q5sQ5tQ5:O2O3O2i2E2bs!x%$EO2eQ!#G:+Q4cQ5;O4eS5vQ4XQ4YQ4dQ!#?[+f0Q1UQ5s!sN$AO2S5w!s4':O2S5x!su6BO4eg028A!st%O2S5yO6O6g028bS5z!sS/4]Q4YQ5;Q5C!#4c${eQ5{g029iS5|!sg$!t''8Q5tO3S5}!s['B!sd,!#AY,~O3S60f0O4Q!t9+8Q5tQ60O4S61eQ61g02;7S62!#P%/;Q3cO2S63!$^~<3;Q3eO2S64Q3fO3S65!sG6hO2S66!$H7-S67!sN6jO2S68!$=z-S69!sN6lO2S6:Q3mO3S6;!sG6nO2S6<Q3oO3S6=!sG6qO2S6>Q3rO3S6?!sG6tO2S6@Q3wO3S6A!sG6xO2S6BQ3{O3S6C!sG6|O2S6DQ4!u<$E!sG543O2S6FQ45O3S6G!sG67O2S6HQ48O3S6I!sG6:O2S6JQ4;O3S6K!sG6<O2S6LQ4?O3S6M!sG6@O2S6NQ4CO3S6O!sG51fO2S6PQ1gp!}8&3S6QQ5JO2S6RO2S6SO2S6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2flQ62Q65Q6_fh!s1$7Q6^fd!s1$9Q6]f`!s1$;Q6\f\!s1$=Q6[fX!s1$?Q6ZfT!s1$AQ6YfP!s1$CQ6XfL!s1$EQ6WfH!s1$GQ6VfD!s1$IQ6Uf@!s1$KQ6Tf<!s1$MQ6Sf8!s1$OQ6Rf7!s1$QQ5Jp+02gQ1eO4!s$A!v^,!|A$Q!#6b';!#6bN8!#6bA8!#6bV7!#6bH8!#6b+6`Q4~!#WE&!uN+4!uN&6`Q5>Q4~Q5@Q34O1O2S6a!sT46!sT,4eQ54O1S6b!sL48!sL15O1S6c!sL4:!tH-@!${b,6d!sQ4<!sQ02FO1S6e!sL4>!sw1]O1S6f!sL4@!sL03vO1S6g!sL4B!sL1zO1S6h!sL4D!sL040O1S6i!sL4F!sL1!vS$j!sL4H!t@1^O1S6k!sL4J!v$1bO1S6l!sL4L!t@1>O1S6m!sL4N!wm0!#Ud$59O1S6nO1S6oO1S6p!s\4P!t&-?!sD&5JO2!s$AS6qeQ6qeg02;RQ6`!|S&]g02<ZS6r!#=p$=:S6sO2S6tg02>BS6uQ1CQ6sQ3bQ4~O4Q4]Q6tQ!s=,dQ6a!s=6gQ6b!s=6iQ6c!s=6kQ6d!s=52FQ6e!sT6pQ6f!s=6sQ6g!s=6aQ6h!s=6IQ6i!s=542Q6j!s=66Q6k!s=69Q6l!s=51]Q6m!s=6YQ6p!s=6dQ5?O4Q4^Q6tO1!#3X6!s$/S6vO3S6weS6xQ6wQ62Q1DQ2LQ1U!%hG6!s%~!s%L4=O1S6!%+[?O1S6!~@${!sLA!s$CS6|O1S6}O2S6~!#J6%DQ2TQ1U!#8h+!sE$70O2S7!#gm$!&L%+p+039O1O2S7!&LR$!s8'!s[&3O2S7!&Kn/!%i1-S75!s[$!#9Z'1GQ6{O1S76O2S77O2S78!sc1E!t@-9!sc$!s8'Q3pO2S7:O2S7!#Bo$DQ3U!xU$2LT!t^&<O2S7=!sD'X!sD%D!sD'>O2S7?!t?01TO2S7@!#Z{%3^O2S7AO2S7B!sM&!sB+4!sd$CO2S7D!si/!#:r$2S7EQ1U!s3$!%1/+!%/8&S7FO2S7GO2S7H!sc&!#oT%t!v:/zO1S7IO2S7JO2S7K!tR33!sB$LO2S7M!u=04BO2S7NQ1UQ4B!ud&OO2S7P!si3!{v%6|!te%QO2S7RO2S7S!t:4`O2S7!v=$U!sk66yO1S7VO2S7WO2S7X!t^/g02>bS7YQ1CQ30Q4`Q1TO4S7ZO2S7[Q1UQ7ZQ!tK%\O2S7]!uC0!s^%!%@K&!sc+!wb$_!sc$^!sc&!tq$a!sc63!s^-bO2S7c!s^$b!s^&dO2S7e!s^72!s^,fO2S7g!s^$f!s^&hO2S7i!s^73!s^,jO2S7k!s^$j!s^&lO2S7m!s^76!s^,nO2S7o!s^$n!s^&!{X$q!s^77!s^,rO2S7s!s^$r!s^&tO2S7u!s^78!s^,vO2S7w!s^$v!s^&xO2S7y!s^79!s^,zO2S7{!s^$z!s^&|O2S7}!s^64f!s^,~O2S80!s^$~!s^%81O2S82!s^7g!s^+83O2S84Q1UQ83!s^&5O2S86!#JB$87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8CO2S8DO2S8EO2S8FO2S8GO2S8HO2S8IO2S8!t2$KO2S8LO2S8MO2S8NO2S8OO2Q62Q2LQ6~!#^m$p-0Q!#^p?Q!#^k8!#\C<g02?>S8P!sE7f3O6S8QO7S8R!#]5+h!#\4Bi2F4__p!#bO$FS8S!u+&1DQ5of!wX$TQ5q!#[m-!s+$FS8Uf0!wl$!&Z4;!&Y7$]!#9|38!%NB'8Wp,1Sp+02DO3!#\Y-!v`y8Q!#_}A!#aY08VO2S8XO3Q5g!#`;/2OO1O3S8Y!#`>%O7S8Z!w;,!#a0E!t-$6}O2S8!#cL'8\!wsC!wk%!wh+f1!wF%f0Q!vq+O2S8]!#`o$!t,%^!x%5f0Q2L!w?:O4Q62Q71Q8O!{5$TQ70!#f|F!wP<!v'@f!v'$!ux'!zuN!uw$U!#d$%!z^2f0!#@['p,4HPB0!#cM0!yr+!vg'!s%$4]Q5Og02?bS8_g02@NS8!#`^%A7S8aQ1CQ3!v}$bQ!s?$Q!s:%!#:7%O2!s6&30O2S8cO3S8dO3g02A`S8eO2!vZ'O3!v\'g02BLS8f!sr$f!t9%BjS8g!vM$f3Q!sA-Q!#p2$3O2S8hf3Q!sK&O4f2!s2,O4f1!s4,!|2[!#3d85O6!|JK!#q&$HO2S8i!|J%!|7-!xR,!tdg6O6S8j!tgH!td%2Q3yO1O2S8kQ8XO3S8l!to0S8m!trF!{:E8i!{:38\O8O8!#75DG4__x!$0?$Gi2H4__x!#~X$H!~\%i2I4__p!sH%I!{+31Df3!~s'f1!~r+Q1Df5!s>&3!#5-%n!sB+!|V$3!s0$f3Q6}O!'@h5!#3F,G!s+$H!#3R$!s+$If0Q2LQ2T!&3F$3PBL!}9,+02@p+02D!}C%LO8!#3v54Q8N!s/$2Q73!#3v%8SQ!#9Z&!#K/$;!&;T'2!s8-+02H!#939!v91!~B&Q8_!}w037O2S8o!s:'!~<13!yB$pQ8d!#Pn$Q!~%%!sn2o!sZ16O2!s713!s7,pQ8c!#Qc&Q!~v1!~x,!~X0!s+&hf4!~T-4!~{64O2!sJ0!~x[g02CH!{_U!|X%!|v&8O2S8q!{j'!}VF8qQ8iO3S8r!}F$k!#37c!~tB!t6&!#4Gc!~jD!uC-Q!#3cG!#5WO7!#7=C[!tQ$i!u^M!#53Eq!#53:!#57D!#5/$!#5#$i2J4__x4!s4$J!#@k%!#5,8CQ!&yW$8nf2!$2S%V!'W'$f3!#573!sI$!#5O'!#Jh$f5!s]+5!#Ad-Q1Df8Q1Sf3f4!#5d,!'Um$f5!#5d<!#5pBJ!#5v1!#L>$!#4e'O2!#6,%!#@:,!#66$!#5/-<!#6<,+02H!#@^&;!#6A58Q8M!s/$5Q77!#6A2!#Ym-5MO2!s5,p,4HLBr!#HM~!#HM-n!z@/!#GOJ76O2!{#'!#GITUf0!$${%!#G>$76!$%,0!#G;'75!v5B!w0&;Q8L!s/$9Q7:!#:K5E!x0&Q2FO2!s5,p+02M!#LU~!#LUK!~r$!vy%2F!vy,!w`V3p!w`_Sf0!'3i'Uf!#`b$!w`8!|K&E!|K-!vt>!wm&=Q8KQ62Q3UQ7<!wm23Wp,2LT!%y;$!#Q1~!#Q1Y3VO2!#Gb<!#P8^3!#5R,!#P'93U!v;<!vy&?Q8J!vy$XQ7>!vy3Zp,2D!sd$D!vy~!vy]Y!vy|Y!vyEX!v;<!vy&BQ8I!s/$@Q7Ag02ClS8s!t9$Sg02DZ!s1+EOO3S8t!#^U%uQ5^g02F4g02FZO2S8v!sw&DQ8H!sw'CQ8uQ!s@+HQ8G!s/$EQ7G!#9$4!$TU$:!$8[+!s5$p+02l!xE~!xE0mO7S8w!#9#UF!#4E]5pO2S8x!#8{%F!#4A>!v0$!v7=!w-&KQ8FQ62Q4RQ7J!w-24S!$;z3!vzo!v[XI!v[Y!vQ+I!vQ:4R!ubA!vM&MQ8E!zo'L!zo0PQ8D!s/$NQ7O!z4y!vDA!#3G$RO2S8yQ!$Dq-Q8Q!#<,KfQ5gg02G@!w?&8yO3S8z!znYQ1SQ3Rf0O2f!$ag&TQ4Af1!tu&{!wR:3Tp,2sp!&6Q$!#?{~!#?{P!#NO7!#O-?zQ5jQ!#ds'!#?kZ!#XX'8{!#Ii0!vR0S!vR<!z_&SQ8C!zy'R!zy0UQ8B!s@'T!s@0XQ8A!s@'W!s@0]Q8@!s/$[Q7\Q!#8T&Q8tQ7ZO4!sN,aQ8?!s/$_Q7`!sN1^!sN/eQ8>!s/$cQ7d!sN1b!sN/iQ8=!s/$gQ7h!sN1f!sN/mQ8<!s/$kQ7l!sN1j!sN/qQ8;!s/$oQ7p!sN1n!sN/uQ8:!s/$sQ7t!sN1r!sN/yQ89!s/$wQ7x!sN1v!sN/}Q88!s/${Q7|!sN1z!sN-82Q87!s/$0Q81!sN1~!sN/6Q5J!s/$4Q85!sN083!sN'!$<bD!s$9!#uL-g02GcS8|!$<z%<!$<zN9!$<zA9!$<zV8!$<zH9O!$<z'8}Q4}O2S8~!|e&~!|e$O!#x+08|Q8}Q50O2S90!sO%90!sO>1O2S91!sO&1!sO>2O2S9!~0&92!#PN$!sO83O2S9!#d%$Q93!#L=$!sO84O2S94!sO&4!tI>5O2S95!sO&5!sO>6O2S9!+,U%96Q3^!sO;7O2S97!sO&7Q4>!sO;8O2S98!sO&8!#A;$!sO89O2S99!sO&9!#>/$!sO76nO2S9:!sO&:Q3!sO<oO2S9;!sO&;!ul=2~Q6oO1S9<O2S9!+%F%9=Q7Q!sW=9<O1S9>O2S9?!sW&?Q3`!sW>>O1S9@O2S9A!sW&AQ7V!sW>@O1S9BO2S9C!sW&C!taABO1S9DO2S9E!sW&E!sWADO1S9FO2S9G!sW&G!sWAFO1S9HO2S9I!sW&I!sWAHO1S9JO2S9K!sW&K!sWAJO1S9LO2S9M!sW&M!sWALO1S9NO2S9O!sW&O!sWANO1S9PO2S9Q!sW&Q!sWAPO1S9RO2S9S!sW&S!sWARO1S9TO2S9U!sW&U!sWATO1S9VO2S9W!sW&W!sW'!$CkD!s$9S9XeQ9Xeg02HgQ8}Q4]Q6rg02J0S9YQ1CO2S9ZQ6uQ!s4$Q4}Q6}O4S9[Q4]Q!s@/50!s@&\!s@41!s@&]!s@42Q76O4S9^!s@43Q3pO4S9_!s@44!st&`!s@45!s@&a!s@46Q3^O4S9b!s@47Q4>O4S9c!s@48Q7FO4S9d!s@49Q7IO4S9e!s@36nQ3!s@$f!s@4o!tj&g!s@39<Q7QO4S9h!s@4>Q3`O4S9i!s@4@Q7VO4S9j!s@4B!st&k!s@4D!s@&l!s@4F!s@&m!s@4H!s@&n!s@4J!s@&o!s@4L!s@&p!s@4N!s@&q!s@4P!s@&r!s@4R!s@&s!s@4T!s@&t!s@4V!s@&uQ4^Q9ZO1S9v!#>A6!s$ES9wO2S9xeS9yQ9xQ62Q!#L$'1T!#>|+;O1Q30f0O3S9z!}R&z!#;]%S9{pB!'7Y$D!sd=!$&i%!si%|!si&|!#8H%S9}!si%S9~!sl@3!sg%:!#?w%:0!sg':1!sg&:2!sgA2!sg%!#?=%:3!sg+4!sg'5!sgA3!sg%!#>[%:6!sg+7!sg'8!sgA6!sg%!#=y%:9Q3a!sg%:!sg';!sgA7!sg%<!sg&<!#>9%S:=!sg'>!sgA8!sg%!#=G%:?Q46!sg%@!sg'A!sgA9!sg%B!sg&BQ!&Sv+;!$8V%:C!sy%D!sy'E!sy@4f!sy%F!sy&FQ1d!sg%G!sg'H!sgAg!sg%!#=#%:I!&Rr6!s%'3QO!$MV4:J!t?%K!t?'L!$?\$:MO2S:NO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2!$2G$JO!tg,f0O2Q9{epB0123Q62Q9~Q:U!sO%KgS:V!&tV$!sN%}!sN-:2Q:TQ1CQ!sI%dl!sI$:1!sI/5Q:S!sI+d!sl&:4!sI/8Q:R!sI,!sl'7!sI/;Q:Q!t_%M?f0O1Q::!sE/>Q:P!sE%N]!sE%=!sE/AQ:O!sE%P9!sE%@!sE/EQ:N!sE%QW!sE%D!sE/HQ:M!sE%S5!sE%G!sE/L!$:;$g02TS!sE%K!sE'!#O4:!y=2g02UoS:W!#No%>!#NoN;!#NoA;!#NoV:!#NoH;!#No+:X!#6{&:Y!{E&Y!#6{%!#6x8:WQ:X!#6q/:Z!s_&Z!#4^%!s_?!#6d&[!sZ&[!sZG!#6W%\!sZ&\!sZG!#6J%!%0A%:]!sZG!#6=%^!sZ&^!#6=%!sZ@!#60%_!sZ&_!#60%!sZ@!#5{%`!sZ&`!#5{%!sZ@!#5n%a!sZ&aQ!#5\$!sZ?!#5O&b!sZ&b!#5O%!sZ@!#5B%c!sZ&cQ!#4j$!sZ&!#GR:S:deQ:deg02W4!{u&=!{uO:!{uB:!{uW9!{uI:!{u+Q!#AE130Q3^!s=5!$VS&7V!sY6!s=:2!s=93!s=96Q3a!s=67Q3I!s=68Q46!s=69Q:C!s=54fQ1d!s=6gQ:JO4Q!#Cu;2S:eeS:fQ:eQ62g02X=!$}9%<Q:XQ6ug02YES:gQ1qg02ZKQ!%BJ$!$OG42z!#;c0hO3S:iQ1}O4S:jO4S:k!#_X%!zX%2}O!$1:%!y\$:hO2!+,~,;O1O2S:lO2!#pBbR!#l7M!#yT22|O2!%0V'!#pMP!+/W$TQ1Vf1!sn%!#hU8!$RS+F!#s2p!$Q9J!uh1:h!#|>&!$RA+<!uyZ]!xM%f1!xK%:l!uy:!$Q5+F!#kN3!#4w'1VQ5sQ:XQ4~O2S:m!vr&!t1%Q:m!t2,O2eg02[QS:nQ:XQ:iO2eQ1qp-0g02\VQ!{2$Q:jO3g02]3!{U-g02^7!sF-S:oO4Q!sm&oO2!%S2,101eQ:keQ1eO4g02^T!|E/4]Q6r!so%O2S:pQ:jQ4^Q:pO1O3S:qO4S:reS:sQ:rg02_]S:tp,2fxQ1Fg02`iS:uQ4qQ4]Q1qQ1}Q4^Q1q!sc%v!s<$?Q6sO1Q5uQ6sQ5:!$Dh$!s<&!sN%wQ6vQ9wQ:qp+03?Q!#7WG<!#7WA<!#7WV;!#7W9S:xQ4`!#7X+<!#3?$yQ4bQ1!%a=%3=Q1pg02bBS:zQ5@Q1uO1S:{!w%$sQ4e!$g/%!s4'!$T/&!s9'6p!sP-2!sP/33!sK,j!s/'k!s/'l!s/&5:!sX,4f!sf,~!sO'b!s/'c!s/'a!sa'A!s8'd!s/'e!s/'f!s|-o!td/4p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!s40x!u|,g!s/'h!s/'i!s/'mQ4^!yr%3!s$aS:|Q4^g02cKS:}O1Q9BQ!#:R$!#_#'!#^n'!#^]'!#^L'!#^;'!#^&'!#]q'!#]`'!#]O'!#]>'!#],'!#\t'!#\c'!#\R'!#\A'!#\0'!#[w'!#[f'!#[U'!#[D'!#[3'!#Zz'!#Zi'!#ZX'!#ZG'!#Z6'9u!s/&!#?x-7Q!#?x=Q!#?x8Q!#?x8Q!#?x8!s=76!s=97!s=98!s=99!s=84f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!#bBZ!s$cS:~Q4]Q:gQ:iQ4^Q:gO1O3S;0Q4^!#=-%:gO2O1S;1!sF'Q4]Q6r!s%'s!#lV$;2Q9YO2S;3Q6sO2S;4Q6uQ!s4$!s/$2Q9YQ6u!sV%!#G?$O4Q33O4Q5:O4Q4^Q;4!tJ%5O9S;6Q60Q5^!#mf$dQS;7Q5P!%Ff$2S;8!sz$!s9+Q!sU$O4S;9O2Q1`Q;8g02eZS;:Q1FQ!#>_$5_Q:vQ:wg02f[Q1n!#>2$g02ggQ1CQ:xO2Q:qO5S;!%Gy+8Q;9O3dQ5`g02hGS;<Q16!%lU$6f1!%l\+6f2O1f1f0O!%KS+heS;=!$SZ%!s/$1O2O3S;>!#C_$!sN%Q;=!$T<$!s/%!%L=+6f3O1!,8E$!sV%S;?Q;>!sB&4O1!t$$!sB&g02iOf2!tO%f0n20!#B\&12!s-%0i2K2b!$d&$Ki2L2b!$tg$Li2M1n!s1$MS;@Q!uW4;?pB112!#`F$L!s+$MS;Af0Q1<Q1oQ1gQ1nO1S;BQ5^Q1CQ1n!wI%!uR$!sK%!uT$Q1<Q;BO2O3dO4i2N1HpB212NS;Cf4!,;$$f0OL!%q^-g02j3S;D!#SU%@!#SUN=!s6,!#B|7!sF+!#B|N<!#SUH=!#\L+;Eg02k8S;FQ;6O1S;G!y:%DQ1!,2Z%Q!,2U$2l<S;Hg02mDQ6vg02nLO2S;IQ;G!#I2$}O3S;J!%<Z%!%s?'B!yl'K!#JM,0!vZ%oOS;L!#H9%>Q;EQ;6O4!%uR4@!#Dl%>Q1pO5S;M!%uU-gQ5sQ;Eg030SS;N!u;&OO2O1g031US;PQ;!vo$>g032\S;Q!sJ&RO3!%us%!#Xo$!yz$1O!%w/0!xJ+A!xJO>!xJB>!xJW=!xJI>!xJ-SQ!x=0!wd5C!wd'T!wd2Q!w_+?Q;S!w_:A!w_&?!w_&U!w_5SQ!wR%Q;PQ;S!sv&!w@9!%{G@!''X%3!'&c$S;V!t:/v!s@,!uc&!%{1=>!%{1A!''/9S;WO!&$^/!y61C!y6O@!y6B@!y6W?!y6I@!y6-X!y6C!+<y%S;Y!y6<AQ;X!y6:!+??%3!+>M$S;Z!y65X!y6/X!sv&!y63!w/0D!w/OA!w/BA!w/W@!w/IA!w/-[Q;Gf1!w/51a!#<e$!w5&F!w5'\!w5<BQ;[!w5:D!w5&B!w5&]!w5+1!w5'[!w5/[!sv&!w51!}=A!'&I%3!'%T$S;^!}=4D!}=JB!}=B!'%x9S;_!}=0!y-+F!y-OC!y-BC!y-WB!y-IC!y--`Q;Gf3!y-86!y--!+An%S;a!y-<E!u}&G!u}OD!u}BD!u}WC!u}ID!u}-b!{8:!+FA%3!+EL$S;c!z++!%[B&;b!{8/b!sS%!{84!v{47!v{-J!v{'d!v{<F!v{&H!v{OE!v{BE!v{WD!v{IE!v{-e!v{:H!v{&F!v{&f!v{+5!v{'e!v{/e!sS%!v{0!#33@!''q%3!'&|$S;g!#333H!#33IF!#33ALf1O2S;h!#366i!#=M0!xw19!#LI$hO3S;j!xn<I!xn&K!xnOH!xnBH!xnWG!xnIH!xn-k!xn:!+KA%3!+JL$S;l!wd+!%d3&;k!xn/k!sS%!xn2!vD-J!vD&L!vDOI!vDBI!vDWH!vDII!vD-m!vD:L!vD&J!vD&n!vD+9!vD'm!vD/m!sS%!vD-!|2A!''0%3!'&;$S;o!|24L!|2JJ!|2B!'&_9S;p!#<?0!x='L!x=&N!x=OK!x=BK!x=WJ!x=IK!x=-q!x=:!+Oa%3!+Nl$S;r!w5+!%ko&!uk%O!ukOL!ukBL!ukWK!ukIL!uk-s!zG/s!u]%!zG0!v+3P!v+&N!v+&t!v++=!yn$uO1S;u!sH,O3S;vf0!$6A&!su$!s[3!va+P!vaOM!vaBM!vaWL!vaIM!va-wQ:{!va+w!up%4^Q:}!#a0$x!vi<Q!vi&O!vi&y!v4+>Q!va%!s@%!}7'e!~#$;vQ;@Q!#]D'vQ;u!#]<&u!#]<2v!#]<+u!#]<%!#]7$!~j'!,gz$uQ1eg033_S;z!s7%O2dO3Q;uO3Q5DQ1=Q;u!sV$!u93S!u9&!,FX$S;{!u9+@f0!s?,O3i2O1b!xs$OS;|f1Q1vf0O6!sx5!'01%3!'/<$S;}!sx+?!#53%!'/V&g034BS;~!#6$=T!ss&R!ss%<0!#6$3R!#6$IP!#6$%S<!#6';V!#6'9<!#WU'!%}K$!{j&!vI-!tZ&!,J=1@!tZ/22!tZ,O!tZ+3O3S<4!t]01afB!#F$,!,JV5S<5O2S<6O2S<7f0!ta$!t<%<6Q!&/i,f@!&/f$<8!&/f9f!'b|$S<9!&/c$<:!sD3hO2S<;!&/`/<<!sK3jO2S<=!&/]/<>!sK3lO2S<?!&/Z$<@!sD3nO2S<A!&/W$<B!sD3qO2S<C!&/T$<D!sD3tO2S<E!&/Q$<F!sD3xO2S<G!&/N$<H!sD3|O2S<I!&/K$<J!sD243O2S<K!&/H$<L!sD37O2S<M!&/E$<N!sD3:O2S<O!&/B$<P!sD3<O2S<Q!&/?$<R!sA0@O2S<S!&/9$<TO2S<UO2S<VO2S<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2!~Z&!y`%S!'ma%=!t=%f0!y+-!~7%p+01EQ<8f8Q3cQ5^!#g/$Q3cQ4]!zb$!'}G$[Q1eO3!s:'fQ4^Q1z!$#@$S<a!#Z]$O!zH$<:Q<`!tS3e!tS13f!tM/AQ<9f8Q3e!tM-eQ!s|2<Q<_!s|3h!uQ5!zp&!t'%f|Q<;f8Q3h!t$-h!t$3>Q<^!t$3j!t$6D!t$/xQ<=f8Q3j!t$-j!t$3@Q<]!t$3l!v$2m!sy+tQ<?f8Q3l!sy-l!sy3BQ<\!sy3n!sy2o!sy+pQ<Af8Q3n!sy-n!sy3DQ<[!sy3q!sy2r!sy+lQ<Cf8Q3q!sy-q!sy3FQ<Z!sy3t!sy2w!sy+hQ<Ef8Q3t!sy-t!sy3HQ<Y!sy3x!sy2{!sy+dQ<Gf8Q3x!sy-x!sy3JQ<X!sy3|!sy14!x`,`Q<If8Q3|!sy-|!sy3LQ<W!sy243!sy25!sy+\Q<Kf8Q43!sy,43!sy3NQ<V!sy37!sy28!sy+XQ<Mf8Q47!sy-7!sy3PQ<U!sy3:!sy2;!sy+TQ<Of8Q4:!sy-:!sy3RQ<T!sy3<!sy2?!sy+PQ<Qf8Q4<!sy-<!sy/!sp2@!sp2C!sp+OQ<Sf8Q4@!sp-@!sp-!$US8!$UY&_f@O1e!u7$4Q<5g034\Q!#=O'!#F`'S!#F`NP!#F`AP!#F`VO!#F`HP!#F`'g035:Q:|Q1f!v#$1Q<3!-$W$1!vH$=Q<3!w0$<4!w3&<1!w%/!#@F'Q!#P|'!w8%!sd'1O!#?[&<1Q<1O3eQ1afA!t>$f0O6i2P1ApB212P!#@y$f:f1g036>f1Q<aQ1|Q5`f0O5O2i2Q2Hr!t,$Q!s+$0O4O4S<bO4O4i2R3Hms!sp$R!#G-$i2S4__rc!s4$S!sX$Ri2T4Hinv!s4$Tf1f0O2n211100001012!$#m%!sF$Ni2U3Hf!tA%U!sSEV2H!-->$V!sRC!s+$1!sL'0!sL-123000i2W1e!u-$Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!uy%[i2\4Hsc!&_K$\i2]3Hs!v$%]i2^2CL!tQ$^!#G;$!&sB/WO2!&P&,!&iM%Q5<Q5_Q5=Q!&hy&<c!$,K'3S<dQ!&P`-!sB,f0Q1SQ5xQ5w!&PJ4<cO4eQ!&P=$Q!&P89<dO3O4S<eeQ<eQ!&P3$!&O{'<cQ5~O3S<f!&Oh5<fO4S<geQ<gQ!&7I$!$nT$!$R-$:sQ:rQ!$H$+Q!$G{-5_!$G{,<hQ!$GV3!$Es$!$Ed5Q!$E_%wO1S<iQ:|!#P<&Q9BQ:~Q;0Q!$3^,;5O9S<jQ<fQ5^Q!$2C3!s@$O4S<k!|S%;8Q!$2>1!tj%!$1v/<k!$1v$Q!$,}<Q;DQ;EQ;FQ<jO1S<l!$'i7Q;HQ;IQ<lO!$'U'<mQ!$'>3Q!$'90<j!#Y]'!$&w7Q;N!tD&n!#S^'!$%:$Q;Q!s@&oO!$&hH;SQ!u20<mQ!$$GB!tm/!$$,7!te-!$$,%!t]:!#`U5!$#k0xp!$#k-!#~l:;X!u:5!#|KA!u:/!#|17!u:-!#|1%!u:4!tL'[Q<l!#z#,<mQ!#ybB!tL/!#yH7!tL-!#yH%!tL2!vX7^!vX4!#y-'!#x/4;`Q<l!#u},<mQ!#u`?;b!u+0!#s<7!u+-!#s<%!u+4!t:+!#rw>;e!t:0!#pS7!t:-!#pS%!t:0!v>7g!v>4!#p9'!#o74<mQ!#n{?;k!tr0!#lW7!tr-!#lW%!tr2!#lW/;m!sx0!#j37!sx-!#j3%!sx-!uj7o!uj4!#iq'!#hr<;q!tX0!#fN4;s!tX/!#dD%!tX0!s`%!#d&2wO1S<pp!#d&-<q!#d&D;wQ<i!t=%!#ac1!#aI/!t$%!#aI6<q!#aI/xQ<pQ5!#aI$wO!#aI1x!#aI'<p!#aI=wQ1eQ!#aD%w!#aD$<p!#aD'<pQ!#`S$x!#`S,!#`90!#gS&!wS&!#`43!#_r0!#a1&!sT%!#^pF!#dp&!sX&7f0Q!#Cl$!#Ce-!#C]-!s+$T!#BTGU!sLH!#CHc!#CC$!#C;$!#C4$!#C,$!#B|$!#Bt$!#Bm$!sp$^f0O1n200212O!sq%2!sz$!s'$i2_2b!sy%_!s+$Oi2`4Hsn'!s4$`i2a2P!vt%ai2b3P3!$Fk$b!u<+0!u<9i2c2P7!s2$c!uB7!sR1d2P6!s2$d!sREe2P!,97$e!#G^Df3P3!s3%f!sSEg3P29!s3$g!sSEh3P28!s3$h!sSEi3P1!v&%i!uVEj3P1!v'%j!sSEk3P1!v+%k!sSEl3P1!x:%l!sSEm3P1!xZ%m!sSEn3P1!#N]$n!v+Eo3P1!s3%o!t$=i2p3Tbd!zD$pi2q3Tx!s3%qi2r3Tbl!s3$ri2s3Tx!s3%si2t3Td!#KR$ti2u3Tl!s3%ui2v4HDT!{;%vi2w4HL!s4&wi2x4Hsp!s4%xi2y3TD!vD%yi2z3TD!u|%z!tz+!{X<{3TL!s`%{!vQE|3TL!t$%|!u|?}1!$o]$}i2~3Cp!#os$~i305C594!st$30!tiD315C593!ym$31!tkD323C!zB%32!sSE33C!tW&3!sS?!u;$343CsbpB2134i353Csn!s3$5!s9%!s2%i363_H!yf$36i372MP!s2$7!tZE82MS!sR$8!sRE93_H!wu$39!sSE:3_H!wu$3:!sSE;3_H!v0%;!sSE<2_H!sR$<!sRC!s+$]!|o?212}!sr%i3=2HD!s2$=!tRE>4HPB'!sT$>!sTE?3HS!sS%?!zy>3@3HL!|d$3@i3A3Hpd!sZ$Ai3B3Hb!{0$3B!zyEC3Hbv!sS$C!sS=i3D4HBI!t=%Di3E4Plen!s\$Ei3F3Ps!s3%F!t>EG3PLB!sS$G!sSEH3Pdl!sS$H!sSEI3Pfc!sS$I!sSEJ5Pb!#\=%3J!sUEK3P!~{%3K!wZ?L3HP!vC%Li3M3P14!sZ$Mi3N2HK!s2$Ni3O3Hsx!s3$Oi3P3HAG!s3$Pi3Q2H!}B%Q!taER3HRC!sS$R!sSES2H!w;%S!{F+!sR<T2!tl&Ti3U1s!s1$Ui3V1m!s1$Vi3W2m!}6%Wi3X4reg!sK%Xo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma head_blk : forall regs m0 m s sx,
  CI m0 m s -> 0 <= sx -> LB + sx + 1 + 1 + 1 <= PBL -> sx + 3 < 2 ^ 31 ->
  KREGS regs -> getr regs 14 = zw sx ->
  let dist := sym_dist s sx in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_compress_block + 0xac)) : word) m s6u_rom)
           (mkst R (if dist =? 0 then ((waddr! (AddrU.f_compress_block + 0x218)) : word) else ((waddr! (AddrU.f_compress_block + 0x118)) : word)) m s6u_rom)
    /\ KREGS R /\ getr R 14 = zw sx
    /\ getr R 18 = zw (sym_lc s sx) /\ getr R 8 = zw dist
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HDT HLBr HLT HLb HPB0 HT Hsn Hsp.
  intros regs m0 m s sx (HB & HRC & HP & HAG) Hsx Hroom Hsx3 HK P14. cbv zeta.
  open_br HB HRC HP.
  destruct HK as (P10 & P13 & P11 & P12 & P15 & P16 & P17 & P28 & P29 & P30 & P5 & P6 & P7 & P31 & P2).
  rewrite sym_dist_eq, PLB. rewrite sym_lc_eq by (first [exact Ppb | rewrite ?Plen, ?PLB; lia]). rewrite PLB.
  pose proof (wb_range (ds_pending_buf s) (LB + sx)) as W0.
  pose proof (wb_range (ds_pending_buf s) (LB + sx + 1)) as W1.
  pose proof HPB0 as HPB0'.
  destruct (Z.eqb_spec (wb (ds_pending_buf s) (LB + sx) + wb (ds_pending_buf s) (LB + sx + 1) * 2 ^ 8) 0) as [CD|CD].
  - run_open 60%nat [false; false; false; false; false; true]
        [RVal (EAdd (EVar 33) (EVar 35)); RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 1)));
         RVal (EApp1 0 (EAdd (EVar 35) (EVar 41))); RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 2)))]
        (KP ++ [(14, EVar 41)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf s). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (nf; rewrite lor_shl8 by (first [apply wb_range | lia]); lia).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|].
    regs_of HR Hfr.
    let A := fresh "A" in symex_reg HR (8%bv : reg) as A; rewrite A; nf.
    rewrite lor_shl8 by (first [apply wb_range | lia]). reflexivity.
  - run_open 60%nat [false; false; false; false; false; false]
        [RVal (EAdd (EVar 33) (EVar 35)); RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 1)));
         RVal (EApp1 0 (EAdd (EVar 35) (EVar 41))); RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 2)))]
        (KP ++ [(14, EVar 41)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf s). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (nf; rewrite lor_shl8 by (first [apply wb_range | lia]); lia).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|].
    regs_of HR Hfr.
    let A := fresh "A" in symex_reg HR (8%bv : reg) as A; rewrite A; nf.
    rewrite lor_shl8 by (first [apply wb_range | lia]). reflexivity.
Qed.

End Walk.
End FXG.
